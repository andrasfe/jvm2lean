/-
  Specs/HttpHead.lean — a head without header fields, from the status line's LF to the end
  (issue #16, stage 3).

  NOT trusted.  The JDK's HTTP/1.1 parser, the status line in its builder (state
  `STATUS_LINE_FOUND_CR`), reads LF CR LF: `readStatusLineFeed` makes the line the parser's
  `statusLine` and its code the `responseCode`, `maybeStartHeaders` takes the CR of the empty
  line, `maybeEndHeaders` its LF — the head has no header fields: the headers are
  `HttpHeaders.NO_HEADERS`, the state `FINISHED`.  The three steps as the parser's `parse` loop
  takes them, from Specs/HttpStatusLine.lean, Specs/HttpHeaderLine.lean, Specs/HttpHeadEnd.lean.
-/
import Specs.HttpHeadEnd

open JVM SpecLib Specs.JDKString Specs.JDKBuffer Specs.HttpStatusLine Specs.HttpHeaderLine Specs.HttpHeaderField
  Specs.HttpHeaderMap Specs.HttpHeadEnd Specs.JDKInteger

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Specs.HttpHead

open GenHttp.jdk_internal_net_http_Http1HeaderParser

/-- **A head without header fields**: on a buffer holding LF CR LF after the status line's CR
    (the status line `HTTP/1.x DDD ...` in the builder: 12 to 15 characters, `DDD` digits worth
    at least 100), and a parser whose map is empty, the three steps leave the parser with the
    line as its `statusLine` (a `LATIN1` string of the line), `Integer.parseInt(DDD)` as its
    `responseCode`, `NO_HEADERS` as its headers, no map, the state `FINISHED`; the buffer is
    past the head. -/
theorem head_noFields (env : Env) {h : Heap} {p b hb sbA va m e0 cmp noh filt : Nat} {cs : List Nat}
    {pos lim off : Nat} {data : Array I32} {fs pfs vs mfs us : Array Value} {S : I64} {MAX : I32}
    {x y z x5 y6 fin : Ref}
    (hrS : SBReady h) (hrD : DigitReady h) (hA : h.started 5452 = true) (hl : LitOK h)
    (hP : Parser h p sbA pfs S MAX vs) (hpsz : 7 ≤ pfs.size) (hp4 : pfs[4]? = some (.ref (.addr m)))
    (hp6 : pfs[6]? = some (.ref x)) (hy : vs[3]? = some (.ref y)) (hxy : x ≠ y) (hz : vs[4]? = some (.ref z))
    (hx5 : vs[5]? = some (.ref x5)) (hy6 : vs[6]? = some (.ref y6)) (hxy56 : x5 ≠ y6) (hfin : vs[12]? = some (.ref fin))
    (hsb : SB h sbA va cs) (hlen : 12 ≤ cs.length) (hpre : cs.take 7 = lit)
    (hdig : ∀ c ∈ (cs.drop 9).take 3, 48 ≤ c ∧ c < 58) (h100 : 100 ≤ decVal ((cs.drop 9).take 3))
    (hU : h.staticsOf? 12763 = some us) (hU10 : us[10]? = some (.ref (.addr filt)))
    (hR : OfReady h e0 cmp noh) (hm : h.get? m = some (.obj 3539 mfs)) (hm4 : mfs[4]? = some (.int 0#32))
    (hB : BufAt h b hb fs pos lim off data) (hroom : pos + 2 < lim)
    (hlf : ubyte data (pos + off) = 10) (hcr : ubyte data (pos + 1 + off) = 13) (hlf2 : ubyte data (pos + 2 + off) = 10) :
    ∃ h1 h2 h3,
      Runs (GenHttp.Prog env) (.invoke (.special «readStatusLineFeed».id) [.ref (.addr p), .ref (.addr b)] h) (.returned none h1) ∧
      Runs (GenHttp.Prog env) (.invoke (.special «maybeStartHeaders».id) [.ref (.addr p), .ref (.addr b)] h1) (.returned none h2) ∧
      Runs (GenHttp.Prog env) (.invoke (.special «maybeEndHeaders».id) [.ref (.addr p), .ref (.addr b)] h2) (.returned none h3) ∧
      ∃ pfs' S1 va1 d1, h3.get? p = some (.obj 12176 pfs') ∧ pfs'[1]? = some (.ref (.addr S1)) ∧
        StrFields h3 S1 va1 0#32 d1 ∧ fieldUnits 0#32 d1 = cs ∧
        pfs'[2]? = some (.int (BitVec.ofNat 32 (decVal ((cs.drop 9).take 3)))) ∧
        pfs'[3]? = some (.ref (.addr noh)) ∧ pfs'[4]? = some (.ref .null) ∧ pfs'[6]? = some (.ref fin) ∧
        (∃ fs', BufAt h3 b hb fs' (pos + 3) lim off data) := by
  obtain ⟨ws, hsp, hmax, D, hD, hD0⟩ := hP.cls
  have npb : p ≠ b := fun e => by have := hP.obj; rw [e, hB.obj] at this; cases this
  have nmb : m ≠ b := fun e => by rw [e, hB.obj] at hm; cases hm
  have nmp : m ≠ p := fun e => by rw [e, hP.obj] at hm; cases hm
  -- (1) the status line's LF
  obtain ⟨h1, r1, ⟨pfs1, S1, va1, d1, h1p, f1_1, hsf1, hu1, f1_2, f1_6, sz1, f1_4, f1_5, ⟨nsb, nva, f1_0, hsb1, -, -⟩⟩,
    ⟨fs1, hB1⟩, k1, -⟩ := readStatusLineFeed_runs env hrS hrD hA hl hP.obj hpsz hP.sb hP.size hp6 hP.st hy hxy hz hsb hlen hpre
      hdig h100 hB (by omega) hlf
  have hso1 : ∀ c, h1.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, k1.statics]
  have hP1 : Parser h1 p nsb pfs1 _ MAX vs :=
    ⟨h1p, f1_0, f1_5, ⟨ws, by rw [hso1]; exact hsp, hmax, D, hD, hD0⟩, by rw [hso1]; exact hP.st⟩
  have nbn : b ≠ nsb := by
    obtain ⟨_, o, _⟩ := hsb1.obj; intro e; rw [← e, hB1.obj] at o; cases o
  have nbv : b ≠ nva := by
    obtain ⟨_, o, _⟩ := hsb1.arr; intro e; rw [← e, hB1.obj] at o; cases o
  have nphb : p ≠ hb := by intro e; have := hB1.fdata; rw [← e, h1p] at this; cases this
  -- (2) the CR of the empty line
  obtain ⟨h2, r2, a2, sb2, ⟨fs2, hB2⟩, s2, d2, keep2, -, -⟩ := maybeStartHeaders_cr env hP1 hx5 hsb1 hB1 (by omega)
    (by rw [show pos + 1 + off = pos + 1 + off from rfl]; exact hcr) ⟨npb, nphb, nbn, nbv⟩
  have hP2 := hP1.after a2 s2
  -- what the classes hold, and the map, at the third step
  have hst2 : h2.statics = h.statics := s2.trans k1.statics
  have hd2 : h2.done = h.done := d2.trans k1.done
  have hso2 : ∀ c, h2.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, hst2]
  have hm2 : h2.get? m = some (.obj 3539 mfs) := by
    rw [keep2 m nmp nmb, k1.objs m (get?_lt hm) nmp nmb]; exact hm
  have hR2 : OfReady h2 e0 cmp noh := by
    obtain ⟨a1, a2', ⟨svs, hsvs, hcmp⟩, ⟨lws, hlw, hlw3, he0⟩, a5, ⟨hvs, hhvs, hnoh⟩⟩ := hR
    have ne0p : e0 ≠ p := by intro e; rw [e, hP.obj] at he0; cases he0
    have ne0b : e0 ≠ b := by intro e; rw [e, hB.obj] at he0; cases he0
    refine ⟨by rw [started_of hst2 hd2]; exact a1, by rw [started_of hst2 hd2]; exact a2',
      ⟨svs, by rw [hso2]; exact hsvs, hcmp⟩, ⟨lws, by rw [hso2]; exact hlw, hlw3, ?_⟩,
      by rw [started_of hst2 hd2]; exact a5, ⟨hvs, by rw [hso2]; exact hhvs, hnoh⟩⟩
    rw [keep2 e0 ne0p ne0b, k1.objs e0 (get?_lt he0) ne0p ne0b]; exact he0
  -- (3) the LF of the empty line
  have hp4' : (pfs1.setIfInBounds 6 (.ref x5))[4]? = some (.ref (.addr m)) := by
    rw [setIf_other (by decide), f1_4]; exact hp4
  obtain ⟨h3, r3, h3p, ⟨fs3, hB3⟩, keep3, -, -⟩ := maybeEndHeaders_crlf env hP2 hp4' (setIf_self (by rw [sz1]; omega))
    hx5 hy6 hxy56 hfin (by rw [hso2]; exact hU) hU10 hR2 hm2 hm4 hB2 (by omega)
    (by rw [show pos + 1 + 1 + off = pos + 2 + off by omega]; exact hlf2) ⟨npb, nmb⟩
  refine ⟨h1, h2, h3, r1, r2, r3, _, S1, va1, d1, h3p, ?_, ?_, hu1, ?_, ?_, ?_, ?_, ⟨fs3, by
    rw [show pos + 3 = pos + 1 + 1 + 1 by omega]; exact hB3⟩⟩
  · rw [setIf_other (by decide), setIf_other (by decide), setIf_other (by decide), setIf_other (by decide)]; exact f1_1
  · obtain ⟨sfs, so, s0, s1⟩ := hsf1.obj
    have nS1p : S1 ≠ p := by intro e; rw [e, h1p] at so; cases so
    have nS1b : S1 ≠ b := by intro e; rw [e, hB1.obj] at so; cases so
    have nvp : va1 ≠ p := by intro e; have := hsf1.arr; rw [e, h1p] at this; cases this
    have nvb : va1 ≠ b := by intro e; have := hsf1.arr; rw [e, hB1.obj] at this; cases this
    have l1 := get?_lt so
    have l2 := get?_lt hsf1.arr
    refine ⟨⟨sfs, ?_, s0, s1⟩, ?_, hsf1.coder01, hsf1.small, hsf1.even⟩
    · have so2 : h2.get? S1 = some (.obj 1 sfs) := by rw [keep2 S1 nS1p nS1b]; exact so
      rw [keep3 S1 (get?_lt so2) nS1p nS1b]; exact so2
    · rw [keep3 va1 (get?_lt (by rw [keep2 va1 nvp nvb]; exact hsf1.arr)) nvp nvb, keep2 va1 nvp nvb]; exact hsf1.arr
  · rw [setIf_other (by decide), setIf_other (by decide), setIf_other (by decide), setIf_other (by decide)]; exact f1_2
  · rw [setIf_other (by decide), setIf_other (by decide)]; exact setIf_self (by simp; omega)
  · rw [setIf_other (by decide)]; exact setIf_self (by simp; omega)
  · exact setIf_self (by simp; omega)

end Specs.HttpHead
