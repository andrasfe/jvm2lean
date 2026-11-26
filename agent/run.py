#!/usr/bin/env python3
"""Spec-deriving agent: reads the evidence for a method, formalises it, proves or refutes it.

The agent loop is hosted by Anthropic (Claude Managed Agents, beta); every tool it can use
is a *custom tool* executed here, on this machine, by agent/tools.py.  So the model never
gets a shell: it can read the pinned subject and the generated Lean, write Lean under
Specs/TheAlgorithms/Agent/, and run the fixed gates.  Whatever it produces is accepted only
if those gates pass (quotes exist, Lean kernel accepts the proofs, counterexamples reproduce
on the JVM).

    python3 agent/run.py setup                 # once: create the agent and its environment
    python3 agent/run.py derive '<regex>'      # one session for the methods matching the regex

Needs `pip install anthropic` and credentials (ANTHROPIC_API_KEY, or `ant auth login`).
Costs: model tokens plus session runtime; session transcripts are stored by Anthropic until
you delete them.  The methods' sources, Javadoc, tests and generated Lean are sent to the API.
"""
import json
import os
import sys

import anthropic

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tools  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
STATE = os.path.join(HERE, ".agent.json")          # ids of the agent and environment (not committed)
MODEL = "claude-opus-5-5"


def setup(client):
    """Create the agent and the environment once; later runs reference them by id."""
    system = open(os.path.join(HERE, "PROTOCOL.md"), encoding="utf-8").read()
    custom = [{"type": "custom", **s} for s in tools.SCHEMAS]
    # No built-in toolset: the agent needs neither a sandbox shell nor the web.
    agent = client.beta.agents.create(name="jvm2lean spec deriver", model=MODEL, system=system, tools=custom)
    environment = client.beta.environments.create(
        name="jvm2lean-spec-deriver",
        config={"type": "cloud", "networking": {"type": "limited"}},
    )
    state = {"agent_id": agent.id, "agent_version": agent.version, "environment_id": environment.id}
    json.dump(state, open(STATE, "w"), indent=1)
    print(f"created agent {agent.id} (version {agent.version}) and environment {environment.id}")


def derive(client, pattern):
    if not os.path.exists(STATE):
        sys.exit("run `python3 agent/run.py setup` first")
    state = json.load(open(STATE))
    session = client.beta.sessions.create(
        agent={"type": "agent", "id": state["agent_id"], "version": state["agent_version"]},
        environment_id=state["environment_id"],
        title=f"jvm2lean specs: {pattern}",
    )
    print(f"session {session.id}")
    task = (
        f"Derive, formalise and decide the documented claims for the converted methods whose key matches "
        f"the regular expression `{pattern}`. Start with list_methods. Follow the protocol; finish with submit."
    )
    # The deliverable is judged by the deterministic local gate (`submit`), which a rubric
    # grader could not run, so the session is started with a plain message, not an outcome.
    with client.beta.sessions.events.stream(session_id=session.id) as stream:
        client.beta.sessions.events.send(
            session_id=session.id,
            events=[{"type": "user.message", "content": [{"type": "text", "text": task}]}],
        )
        for event in stream:
            if event.type == "agent.message":
                for block in event.content:
                    if block.type == "text":
                        print(block.text, end="", flush=True)
            elif event.type == "agent.custom_tool_use":
                print(f"\n[tool] {event.name} {json.dumps(event.input)[:160]}", flush=True)
                result = tools.call(event.name, event.input)
                client.beta.sessions.events.send(
                    session_id=session.id,
                    events=[{
                        "type": "user.custom_tool_result",
                        "custom_tool_use_id": event.id,
                        "content": [{"type": "text", "text": result}],
                    }],
                )
            elif event.type == "session.status_idle":
                if event.stop_reason.type != "requires_action":   # requires_action: waiting for a tool result
                    break
            elif event.type == "session.status_terminated":
                break
    print("\n--- session ended; the final word is the gate:")
    print(tools.submit())


def main():
    if len(sys.argv) < 2 or sys.argv[1] not in ("setup", "derive"):
        sys.exit(__doc__)
    client = anthropic.Anthropic()
    if sys.argv[1] == "setup":
        setup(client)
    else:
        derive(client, sys.argv[2] if len(sys.argv) > 2 else ".")


if __name__ == "__main__":
    main()
