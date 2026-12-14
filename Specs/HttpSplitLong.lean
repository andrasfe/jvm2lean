/-
  Specs/HttpSplitLong.lean — a head split across two buffers, its lines of any length (issue #16).

  NOT trusted.  As `Specs/HttpSplit.lean`, with the builder of a line of any capacity
  (`Specs/HttpLong.lean`): the first buffer ends inside a field's line, which the builder keeps,
  growing, until the second buffer gives the rest.
-/
import Specs.HttpSplit
import Specs.HttpLong

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Specs.HttpSplitLong

open JVM SpecLib Specs.JDKString Specs.HttpStatusLine Specs.HttpHeaderLine Specs.HttpHeaderField Specs.HttpHeaderMap
  Specs.HttpHeaderAdd Specs.HttpHeadEnd Specs.HttpHeadersOf Specs.PipeIO Specs.JDKBuffer Specs.HttpHeadOne Specs.HttpTwo
  Specs.HttpFormat Specs.HttpLong Specs.HttpSplit
open Specs.JDKInteger (DigitReady decVal)

open GenHttp.jdk_internal_net_http_Http1HeaderParser in
/-- **The loop** of `readResumeHeader` with a builder of any capacity, the buffer ending inside the line (as
    `header_loop_out`).

    (Orig.:) The loop of `readResumeHeader` (blocks `b34` to `b76`), by induction on what is left of
    the line: with `j` of its `n` characters read into the builder, it reads the rest (a tab as
    a space), then the CR after them, and sets the state to `HEADER_FOUND_CR` (static 8). -/
theorem header_loop_outC (env : Env) {h0 : Heap} {p sbA va b hb cap0 : Nat} {cs : List Nat} {pos lim off n : Nat}
    {data : Array I32} {pfs : Array Value} {M : I64} {x : Ref} {vs : Array Value}
    (hr : SBGrowReady h0) (hp : h0.get? p = some (.obj 12176 pfs)) (hp0 : pfs[0]? = some (.ref (.addr sbA)))
    (hst : h0.staticsOf? 12181 = some vs) (hx : vs[8]? = some (.ref x))
    (hne : p ≠ b ∧ p ≠ sbA ∧ p ≠ va ∧ p ≠ hb ∧ b ≠ sbA ∧ b ≠ va ∧ hb ≠ sbA ∧ hb ≠ va)
    (hlt0 : p < h0.size ∧ b < h0.size ∧ hb < h0.size)
    (hline : ∀ i < n, ubyte data (pos + off + i) ≠ 13 ∧ ubyte data (pos + off + i) ≠ 10)
    (hend : pos + n = lim)
    (hbig : 4 * (cap0 + cs.length + n) + 2 ≤ softMax) (hM : (n : Int) ≤ M.toInt) :
    ∀ (k j : Nat) (l5 : Value) (H : Heap), j + k = n → ReadHC h0 p sbA va b hb cap0 cs pos lim off data H j →
      ∃ h', AReaches (GenHttp.Prog env) («readResumeHeader».step (GenHttp.Prog env))
          (.b34 (.addr p) (.addr b) M (BitVec.ofNat 32 j) l5) H (.returned none h') ∧
        (∃ v c, SBC h' sbA v (cs ++ headerFrom data (pos + off) n) c ∧ (v = va ∨ h0.size ≤ v) ∧
          c ≤ max cap0 (2 * (cs.length + n))) ∧ (∃ fs, BufAt h' b hb fs (pos + n) lim off data) ∧
        h'.get? p = some (.obj 12176 pfs) ∧ h'.statics = h0.statics ∧ h'.done = h0.done ∧
        (∀ a, a < h0.size → a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → h'.get? a = h0.get? a) ∧ h0.size ≤ h'.size ∧
        h'.mirrors = h0.mirrors ∧ h'.strings = h0.strings := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := hne
  obtain ⟨lp, lb, lhb⟩ := hlt0
  have hbig' : 4 * (cap0 + cs.length + n) + 2 ≤ 2147483639 := hbig
  intro k
  induction k with
  | zero =>
    intro j l5 H hj hR
    simp only [Nat.add_zero] at hj
    subst hj
    obtain ⟨fs, hB⟩ := hR.buf
    refine ⟨H, ?_, hR.sb, ⟨fs, hB⟩, hR.parser.trans hp, hR.statics, hR.done, hR.others, hR.grows, hR.mirrors, hR.strs⟩
    simp only [AReaches, «readResumeHeader».step, «readResumeHeader».step_b34]
    refine ARun.callRet (hasRemaining_runs (bufProg_http env) hB) rfl ?_
    simp only [show decide (pos + j < lim) = false by simp; omega, Bool.cond_false, decide_true, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«readResumeHeader».step, «readResumeHeader».step_b77]
    exact ARun.halt
  | succ k ih =>
    intro j l5 H hj hR
    obtain ⟨fs, hB⟩ := hR.buf
    obtain ⟨v, cc, hsbv, hv, hcc⟩ := hR.sb
    have nbv : b ≠ v := by rcases hv with e | e <;> have := hR.grows <;> omega
    have npv : p ≠ v := by rcases hv with e | e <;> have := hR.grows <;> omega
    have nhv : hb ≠ v := by rcases hv with e | e <;> have := hR.grows <;> omega
    have hjn : j < n := by omega
    have hHp : H.get? p = some (.obj 12176 pfs) := hR.parser.trans hp
    obtain ⟨ch, hch⟩ : ∃ ch, ch = ubyte data (pos + off + j) := ⟨_, rfl⟩
    have hbyte : ubyte data (pos + j + off) = ch := by rw [show pos + j + off = pos + off + j by omega, hch]
    have hchl : ch < 256 := hch ▸ ubyte_lt _ _
    obtain ⟨hn13, hn10⟩ := hline j hjn
    rw [← hch] at hn13 hn10
    have h1p : (advanced H b fs (pos + j)).get? p = some (.obj 12176 pfs) := by
      simp only [advanced]; rw [get?_put_ne n1]; exact hHp
    have hsb1 : SBC (advanced H b fs (pos + j)) sbA v (cs ++ headerFrom data (pos + off) j) cc :=
      Specs.HttpFormat.SBC.keep hsbv (by simp only [advanced]; rw [get?_put_ne (Ne.symm n5)])
        (by simp only [advanced]; rw [get?_put_ne (Ne.symm nbv)])
    have hr1 : SBGrowReady (advanced H b fs (pos + j)) := hr.of_statics (by simp only [advanced, Heap.put]; exact hR.statics)
      (by simp only [advanced, Heap.put]; exact hR.done)
    have hlenj : (cs ++ headerFrom data (pos + off) j).length = cs.length + j := by simp [headerFrom_length]
    obtain ⟨H2, va2, hap, hsb2, hv2, hgr2, hk2, hst2, hdn2, hmi2, hstr2⟩ :=
      sbc_append (sbGrowProg_http env) hr1 hsb1 (hdr ch) (hdr_lt hchl) (by have := hsb1.fits; omega)
    have s1 : (advanced H b fs (pos + j)).size = H.size := by simp [advanced, size_put]
    have hR2 : ReadHC h0 p sbA va b hb cap0 cs pos lim off data H2 (j + 1) := by
      refine ⟨⟨va2, capAfter (cs ++ headerFrom data (pos + off) j).length cc, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [headerFrom_succ, ← List.append_assoc, ← hch]; exact hsb2
      · rcases hv2 with e | e
        · rw [e]; exact hv
        · right; have := hR.grows; omega
      · have hf := hsb1.fits
        rw [hlenj] at hf ⊢
        unfold capAfter; split <;> omega
      · rw [show pos + (j + 1) = pos + j + 1 by omega]
        exact ⟨_, (hB.advance (by omega)).frame (by rw [hk2 b (by rw [s1]; have := hR.grows; omega) n5 nbv])
          (by rw [hk2 hb (by rw [s1]; have := hR.grows; omega) n7 nhv])⟩
      · rw [hk2 p (by rw [s1]; have := hR.grows; omega) n2 npv]; exact h1p.trans hp.symm
      · rw [hst2]; simp only [advanced, Heap.put]; exact hR.statics
      · rw [hdn2]; simp only [advanced, Heap.put]; exact hR.done
      · intro a ha hap hab has hav
        have nav : a ≠ v := by rcases hv with e | e <;> omega
        rw [hk2 a (by rw [s1]; have := hR.grows; omega) has nav]; simp only [advanced]; rw [get?_put_ne hab]
        exact hR.others a ha hap hab has hav
      · have := hR.grows; rw [s1] at hgr2; omega
      · rw [hmi2]; simp only [advanced, Heap.put]; exact hR.mirrors
      · rw [hstr2]; simp only [advanced, Heap.put]; exact hR.strs
    obtain ⟨h', hrun, rest⟩ := ih (j + 1) (.int (BitVec.ofNat 32 (hdr ch))) H2 (by omega) hR2
    refine ⟨h', ?_, rest⟩
    simp only [AReaches, «readResumeHeader».step, «readResumeHeader».step_b34]
    refine ARun.callRet (hasRemaining_runs (bufProg_http env) hB) rfl ?_
    simp only [show decide (pos + j < lim) = true by simp; omega, Bool.cond_true,
      show decide ((1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
    refine ARun.jump ?_
    simp only [«readResumeHeader».step, «readResumeHeader».step_b37]
    refine ARun.callRet (get_runs env hB (by omega)) rfl ?_
    have e13 := ofNat_ne_of_lt hchl (by decide : 13 < 256) hn13
    have e10 := ofNat_ne_of_lt hchl (by decide : 10 < 256) hn10
    simp only [hbyte]
    simp only [show (13#32 : I32) = BitVec.ofNat 32 13 from rfl, e13, Bool.not_false, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«readResumeHeader».step, «readResumeHeader».step_b48, show (10#32 : I32) = BitVec.ofNat 32 10 from rfl,
      e10, Bool.not_false, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«readResumeHeader».step, «readResumeHeader».step_b55]
    by_cases h9 : ch = 9
    · subst h9
      simp only [show decide (BitVec.ofNat 32 9 = 9#32) = true by decide, Bool.not_true, Bool.cond_false]
      refine ARun.jump ?_
      simp only [«readResumeHeader».step, «readResumeHeader».step_b58]
      refine ARun.jump ?_
      simp only [«readResumeHeader».step, «readResumeHeader».step_b60, Heap.withField, Heap.withObj, h1p, hp0, RetTy.proj]
      refine ARun.callRet (show Runs _ _ (.returned _ H2) from hap) rfl ?_
      simp only [count_ok j M (by omega) (by omega), Bool.cond_true, ofNat_add]
      refine ARun.jump ?_
      simp only [«readResumeHeader».step, «readResumeHeader».step_b76]
      exact ARun.jump hrun
    · have e9 := ofNat_ne_of_lt hchl (by decide : 9 < 256) h9
      simp only [show (9#32 : I32) = BitVec.ofNat 32 9 from rfl, e9, Bool.not_false, Bool.cond_true]
      refine ARun.jump ?_
      simp only [«readResumeHeader».step, «readResumeHeader».step_b60, Heap.withField, Heap.withObj, h1p, hp0, RetTy.proj]
      have hh : hdr ch = ch := by simp [hdr, h9]
      rw [hh] at hap hrun
      refine ARun.callRet hap rfl ?_
      simp only [count_ok j M (by omega) (by omega), Bool.cond_true, ofNat_add]
      refine ARun.jump ?_
      simp only [«readResumeHeader».step, «readResumeHeader».step_b76]
      exact ARun.jump hrun

open GenHttp.jdk_internal_net_http_Http1HeaderParser in
/-- (With a builder of any capacity.) **`readResumeHeader(input)`** on a buffer that ends before the line's CR: its `n` characters go
    into the builder; the method returns, and the state stays `HEADER`. -/
theorem readResumeHeader_outC (env : Env) {h : Heap} {p sbA va b hb cap : Nat} {cs : List Nat} {pfs vs fs : Array Value}
    {S : I64} {MAX : I32} {pos lim off n : Nat} {data : Array I32} {x : Ref}
    (hr : SBGrowReady h) (hP : Parser h p sbA pfs S MAX vs) (hx : vs[8]? = some (.ref x)) (hsb : SBC h sbA va cs cap)
    (hB : BufAt h b hb fs pos lim off data)
    (hne : p ≠ b ∧ p ≠ hb ∧ b ≠ sbA ∧ b ≠ va ∧ hb ≠ sbA ∧ hb ≠ va)
    (hline : ∀ i < n, ubyte data (pos + off + i) ≠ 13 ∧ ubyte data (pos + off + i) ≠ 10)
    (hend : pos + n = lim)
    (hbig : 4 * (cap + cs.length + n) + 2 ≤ softMax) (hM : (n : Int) ≤ (readMax MAX S cs.length).toInt) :
    ∃ h', Runs (GenHttp.Prog env) (.invoke (.special «readResumeHeader».id) [.ref (.addr p), .ref (.addr b)] h) (.returned none h') ∧
      h'.get? p = some (.obj 12176 pfs) ∧ (∃ v c, SBC h' sbA v (cs ++ headerFrom data (pos + off) n) c ∧
        (v = va ∨ h.size ≤ v) ∧ c ≤ max cap (2 * (cs.length + n))) ∧
      (∃ fs', BufAt h' b hb fs' (pos + n) lim off data) ∧ h'.statics = h.statics ∧ h'.done = h.done ∧
      (∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → h'.get? a = h.get? a) ∧ h.size ≤ h'.size ∧
      h'.mirrors = h.mirrors ∧
      h'.strings = h.strings := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hne
  obtain ⟨ws, hsp, hmax, D, hD, hD0⟩ := hP.cls
  have nps : p ≠ sbA := by obtain ⟨_, o, _⟩ := hsb.obj; intro e; rw [← e, hP.obj] at o; cases o
  have npv : p ≠ va := by obtain ⟨_, o, _⟩ := hsb.arr; intro e; rw [← e, hP.obj] at o; cases o
  have hR : ReadHC h p sbA va b hb cap cs pos lim off data h 0 :=
    ⟨⟨va, cap, by simpa [headerFrom, lineFrom] using hsb, Or.inl rfl, by omega⟩, ⟨fs, by simpa using hB⟩, rfl, rfl,
      rfl, fun _ _ _ _ _ _ => rfl, Nat.le_refl _, rfl, rfl⟩
  obtain ⟨h', hrun, hsb', hB', hA, hs', hd', ho', hg', hm', hstr'⟩ := header_loop_outC env hr hP.obj hP.sb hP.st hx
    ⟨n1, nps, npv, n2, n3, n4, n5, n6⟩ ⟨get?_lt hP.obj, get?_lt hB.obj, get?_lt hB.fdata⟩ hline hend hbig hM n 0 .top h
    (by omega) hR
  refine ⟨h', runs_special («readResumeHeader».at_prog env) rfl ((«readResumeHeader».correct _ _ _ h _).2 ?_),
    hA, hsb', hB', hs', hd', ho', hg', hm', hstr'⟩
  simp only [AReaches, «readResumeHeader».step, «readResumeHeader».step_b0]
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsp])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hsp, hD, RetTy.proj, noassert hD0, Bool.cond_true]
  refine ARun.jump ?_
  simp only [«readResumeHeader».step, «readResumeHeader».step_b10]
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsp])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hsp, hD, RetTy.proj, noassert hD0, Bool.cond_true]
  refine ARun.jump ?_
  simp only [«readResumeHeader».step, «readResumeHeader».step_b19]
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsp])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hsp, hmax, RetTy.proj, Heap.withField, Heap.withObj, hP.obj, hP.size,
    hP.sb]
  refine ARun.callRet (sbc_length (sbGrowProg_http env).toSBProg hsb 9767 (sbGrowProg_http env).toSBProg.sbLengthSel) rfl ?_
  exact ARun.jump hrun

end Specs.HttpSplitLong
