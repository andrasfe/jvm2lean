/-
  Specs/HttpHeaderAdd.lean — a header field enters the parser's map (issue #16, stage 3b).

  NOT trusted.  `Http1HeaderParser.addHeaderFromString(line)`, from GenHttp's lifted bytecode: a
  header line `name: value` (the name a token of `tchar`s without capitals, before the first
  `:`; the value after it, cut of the spaces around it) adds the value under the name, in a new
  list, to the parser's map of header fields — here the first field, into a new `HashMap`
  (Specs/HttpHeaderMap.lean) — and adds the field's size to the parser's `size`.  The checks on
  the way (`indexOf`, `substring`, `isEmpty`, `isValidName`, `trim`, `isValidValue`, `newSize`,
  `toLowerCase(Locale.US)`) are those of Specs/HttpHeaderField.lean and Specs/JDK*.lean.
-/
import Specs.HttpHeaderMap

open JVM SpecLib Specs.JDKString Specs.HttpStatusLine Specs.HttpHeaderLine Specs.HttpHeaderField Specs.HttpHeaderMap

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Specs.HttpHeaderAdd

open GenHttp.jdk_internal_net_http_Http1HeaderParser

/-- The size `newSize` adds for a header field: name, value, 32. -/
def grown (S : I64) (nl vl : Nat) : I64 :=
  ((S + BitVec.signExtend 64 (BitVec.ofNat 32 nl)) + BitVec.signExtend 64 (BitVec.ofNat 32 vl)) + 32#64

/-- **`newSize(size, name, value)`** within the limit (`MAX_HTTP_HEADER_SIZE`, static 5, is not
    positive, or the new size is not above it): the new size. -/
theorem newSize_runs (env : Env) {h : Heap} {ws : Array Value} {MAX : I32} {S : I64} {nl vl : Nat}
    (hsp : h.staticsOf? 12176 = some ws) (hmax : ws[5]? = some (.int MAX))
    (hok : BitVec.sle MAX 0#32 = true ∨ BitVec.sle (lcmpVal (grown S nl vl) (BitVec.signExtend 64 MAX)) 0#32 = true) :
    Calls (GenHttp.Prog env) 12176 «newSize».id [.long S, .int (BitVec.ofNat 32 nl), .int (BitVec.ofNat 32 vl)] h
      (.returned (some (.long (grown S nl vl))) h) := by
  rw [«newSize».calls_iff env _ _ _ h (by simp [Heap.started, hsp])]
  simp only [AReaches, «newSize».step, «newSize».step_b0]
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsp])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hsp, hmax, RetTy.proj]
  by_cases h0 : BitVec.sle MAX 0#32 = true
  · simp only [h0, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«newSize».step, «newSize».step_b35, grown]
    exact ARun.halt
  · have h1 : BitVec.sle (lcmpVal (grown S nl vl) (BitVec.signExtend 64 MAX)) 0#32 = true := by
      rcases hok with e | e
      · exact absurd e h0
      · exact e
    simp only [Bool.not_eq_true] at h0
    simp only [h0, Bool.cond_false]
    refine ARun.jump ?_
    simp only [«newSize».step, «newSize».step_b12]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsp])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hsp, hmax, RetTy.proj, show
      ((S + BitVec.signExtend 64 (BitVec.ofNat 32 nl)) + BitVec.signExtend 64 (BitVec.ofNat 32 vl)) + 32#64 = grown S nl vl
      from rfl, h1, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«newSize».step, «newSize».step_b35]
    exact ARun.halt

/-- **`substring(b)`** of a `LATIN1` string, `1 ≤ b < length`: `substring(b, length())`. -/
theorem substring1_runs (env : Env) {h : Heap} {a va : Nat} {data : Array I32} (hr : SBReady h)
    (hf : StrFields h a va 0#32 data) (b : Nat) (hb : 1 ≤ b) (hbe : b < data.size) :
    ∃ h', Runs (GenHttp.Prog env) (.invoke (.virtual GenHttp.java_lang_String.«substring_I_Ljava_lang_String».id)
        [.ref (.addr a), .int (BitVec.ofNat 32 b)] h) (.returned (some (.ref (.addr h.size))) h') ∧
      StrFields h' h.size (h.size + 1) 0#32 (Specs.JDKSubstring.ranged data b data.size) ∧ Frame h h' h.size ∧
      h'.size = h.size + 2 ∧ Specs.JDKSubstring.Unhashed h' h.size := by
  obtain ⟨fs, hobj, _, _⟩ := hf.obj
  obtain ⟨h', hsub, hsf, hfr, hsz, hun⟩ :=
    Specs.JDKSubstring.substring_runs (subProg_http env) hr hf b data.size (Or.inl hb) hbe (Nat.le_refl _)
  refine ⟨h', runs_virtual_of_select hobj rfl (GenHttp.java_lang_String.«substring_I_Ljava_lang_String».at_prog env) rfl
    ((GenHttp.java_lang_String.«substring_I_Ljava_lang_String».correct _ _ _ h _).2 ?_), hsf, hfr, hsz, hun⟩
  simp only [AReaches, GenHttp.java_lang_String.«substring_I_Ljava_lang_String».step,
    GenHttp.java_lang_String.«substring_I_Ljava_lang_String».step_b0]
  have hlen := length_runs (strProg_http env) hr.str hf
  rw [show (fieldUnits 0#32 data).length = data.size by rw [fieldUnits_length (Or.inl rfl)]; rfl] at hlen
  refine ARun.callRet hlen rfl ?_
  exact ARun.callRet hsub rfl ARun.halt

/-! ### What the classes hold -/

/-- What `addHeaderFromString` needs of the classes: the strings', builders' and
    `CharacterDataLatin1`'s (`SBReady`, `LowerReady`), `Utils`' tables (`TcharTable`,
    `VcharTable`), `ArrayList`'s empty array (`ListReady`), the lambda's object (static 0 of its
    class), `Locale.US` (static 15 of `Locale`), the classes it enters initialised, and
    assertions disabled with the parser's `MAX_HTTP_HEADER_SIZE`. -/
structure FieldReady (h : Heap) (e0 f loc : Nat) (MAX : I32) : Prop where
  sb : SBReady h
  arrays : h.started 5452 = true
  byte : h.started 2180 = true
  hashMap : h.started 3539 = true
  node : h.started 3548 = true
  tchar : TcharTable h
  vchar : VcharTable h
  lower : LowerReady h
  list : ListReady h e0
  lam : ∃ vs ffs, h.staticsOf? 12180 = some vs ∧ vs[0]? = some (.ref (.addr f)) ∧ h.get? f = some (.obj 12180 ffs)
  locale : ∃ vs, h.staticsOf? 3624 = some vs ∧ vs[15]? = some (.ref (.addr loc))
  parser : ∃ ws, h.staticsOf? 12176 = some ws ∧ ws[5]? = some (.int MAX) ∧ ∃ D, ws[6]? = some (.int D) ∧ D ≠ 0#32

/-- The classes hold the same after a step that keeps the statics and every object but two
    objects of other kinds (the parser and the map: no array, no object of these classes). -/
theorem FieldReady.keep {h H : Heap} {e0 f loc p m : Nat} {MAX : I32} {pfs mfs : Array Value}
    (hR : FieldReady h e0 f loc MAX) (hp : h.get? p = some (.obj 12176 pfs)) (hm : h.get? m = some (.obj 3539 mfs))
    (hs : H.statics = h.statics) (hd : H.done = h.done)
    (hkeep : ∀ x, x < h.size → x ≠ p → x ≠ m → H.get? x = h.get? x) : FieldReady H e0 f loc MAX := by
  have hso : ∀ c, H.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, hs]
  have hst : ∀ c, H.started c = h.started c := fun c => started_of hs hd c
  have kept : ∀ x o, h.get? x = some o → (∀ fs, o ≠ .obj 12176 fs) → (∀ fs, o ≠ .obj 3539 fs) → H.get? x = some o := by
    intro x o hx n1 n2
    rw [hkeep x (get?_lt hx) (by intro e; rw [e, hp] at hx; cases hx; exact n1 _ rfl)
      (by intro e; rw [e, hm] at hx; cases hx; exact n2 _ rfl)]; exact hx
  obtain ⟨sb, ha, hb, hhm, hn, ⟨us, t, T, hu, hu30, ht, hT, hTc⟩, ⟨us', t', T', hu', hu31, ht', hT', hTc'⟩,
    ⟨vs, ia, fs, ba, B, hv, hv2, hia, hv4, hB, hBs, hBs2, hBc⟩, ⟨ws, hw, hw3, he0⟩, ⟨ls, ffs, hl, hl0, hf⟩,
    ⟨cs, hc, hc15⟩, ⟨ps, hps, hps5, D, hD, hD0⟩⟩ := hR
  refine ⟨sb.of_statics hs hd, by rw [hst]; exact ha, by rw [hst]; exact hb, by rw [hst]; exact hhm, by rw [hst]; exact hn,
    ⟨us, t, T, by rw [hso]; exact hu, hu30, kept _ _ ht (fun _ => by simp) (fun _ => by simp), hT, hTc⟩,
    ⟨us', t', T', by rw [hso]; exact hu', hu31, kept _ _ ht' (fun _ => by simp) (fun _ => by simp), hT', hTc'⟩,
    ⟨vs, ia, fs, ba, B, by rw [hso]; exact hv, hv2, kept _ _ hia (fun _ => by simp) (fun _ => by simp), hv4,
      kept _ _ hB (fun _ => by simp) (fun _ => by simp), hBs, hBs2, hBc⟩,
    ⟨ws, by rw [hso]; exact hw, hw3, kept _ _ he0 (fun _ => by simp) (fun _ => by simp)⟩,
    ⟨ls, ffs, by rw [hso]; exact hl, hl0, kept _ _ hf (fun _ => by simp) (fun _ => by simp)⟩,
    ⟨cs, by rw [hso]; exact hc, hc15⟩, ⟨ps, by rw [hso]; exact hps, hps5, D, hD, hD0⟩⟩

/-- The bytes of a part of an array. -/
theorem ubyte_ranged (D : Array I32) (b e i : Nat) (hi : i < e - b) (he : e ≤ D.size) :
    ubyte (Specs.JDKSubstring.ranged D b e) i = ubyte D (b + i) := by
  simp only [ubyte, Specs.JDKSubstring.ranged, Array.getD_eq_getD_getElem?]
  rw [copyWithin_from_getElem? _ _ _ _ _ (by omega) (by simp), if_pos hi]

/-! ### `addHeaderFromString(line)` -/

/-- The first `:` of the line is at `idx`: no character before it is one. -/
theorem colon_at {D : Array I32} {idx : Nat} (hc : ubyte D idx = 58) (hn : idx < D.size)
    (hbefore : ∀ i < idx, ubyte D i ≠ 58) :
    (fieldUnits 0#32 D).findIdx? (· = (58#32 : I32).toNat) = some idx := by
  have hu : ∀ i < D.size, (fieldUnits 0#32 D)[i]? = some (ubyte D i) := by
    intro i hi; simp [fieldUnits, ubyte, hi, Array.getD_eq_getD_getElem?]
  rw [List.findIdx?_eq_some_iff_getElem]
  have hl : idx < (fieldUnits 0#32 D).length := by rw [fieldUnits_length (Or.inl rfl)]; simpa using hn
  refine ⟨hl, ?_, ?_⟩
  · have := hu idx hn; rw [List.getElem?_eq_getElem hl] at this; simp only [Option.some.injEq] at this
    rw [this, hc]; rfl
  · intro j hj
    have hjn : j < D.size := by omega
    have := hu j hjn; rw [List.getElem?_eq_getElem (by rw [fieldUnits_length (Or.inl rfl)]; simpa using hjn)] at this
    simp only [Option.some.injEq] at this
    rw [this]; simpa using hbefore j hj

theorem ranged_size (D : Array I32) (b e : Nat) : (Specs.JDKSubstring.ranged D b e).size = e - b := by
  simp only [Specs.JDKSubstring.ranged]; rw [Specs.JDKSubstring.copyWithin_size]; simp

theorem mem_units {d : Array I32} {c : Nat} (hc : c ∈ fieldUnits 0#32 d) : ∃ i < d.size, ubyte d i = c := by
  simp only [fieldUnits, decide_true, Bool.cond_true, List.mem_map] at hc
  obtain ⟨x, hx, rfl⟩ := hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  refine ⟨i, by simpa using hi, ?_⟩
  simp [ubyte, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hi)]

theorem _root_.Specs.JDKString.StrFields.keep {h H : Heap} {a va : Nat} {coder : I32} {data : Array I32} (hf : StrFields h a va coder data)
    (e1 : H.get? a = h.get? a) (e2 : H.get? va = h.get? va) : StrFields H a va coder data := by
  obtain ⟨fs, o, r⟩ := hf.obj
  exact ⟨⟨fs, e1 ▸ o, r⟩, e2 ▸ hf.arr, hf.coder01, hf.small, hf.even⟩

/-- `:` (58) is no `tchar`. -/
theorem colon_not_tchar : (58 : Nat) ∉ tchars := by decide

/-- What the parser's map and the heap hold once the first header field is filed (addresses past
    the heap's end before: the name at `n`, the value at `n + 4`, the table at `n + 6`, the list
    at `n + 7`, the node at `n + 8`, the list's array at `n + 9`). -/
structure Filed (h' : Heap) (n p m : Nat) (pfs mfs : Array Value) (mc : I32) (S : I64) (D : Array I32)
    (idx L E : Nat) : Prop where
  parser : h'.get? p = some (.obj 12176 (pfs.setIfInBounds 5 (.long (grown S idx (E - L)))))
  map : h'.get? m = some (.obj 3539 (mapAfter mfs (n + 6) mc))
  table : h'.get? (n + 6) = some (.rarr (.cls 3548) ((Array.replicate 16 .null).setIfInBounds
    ((16#32 - 1#32) &&& spread (hashFrom 0#32 (lineFrom D 0 idx))).toNat (.addr (n + 8))))
  node : h'.get? (n + 8) = some (.obj 3548 (nodeFields (spread (hashFrom 0#32 (lineFrom D 0 idx))) (.addr n) (.addr (n + 7)) .null))
  name : StrFields h' n (n + 1) 0#32 (Specs.JDKSubstring.ranged D 0 idx)
  list : h'.get? (n + 7) = some (.obj 3417 #[.int 1#32, .ref (.addr (n + 9)), .int 1#32])
  elems : h'.get? (n + 9) = some (.rarr (.cls 0) ((Array.replicate 10 .null).setIfInBounds 0 (.addr (n + 4))))
  value : StrFields h' (n + 4) (n + 5) 0#32
    (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E)

theorem addedHeap_get_ne {h : Heap} {b e e0 x : Nat} {mc : I32} (hxb : x ≠ b) (hx : x < h.size) :
    (addedHeap h b e e0 mc).get? x = h.get? x := by
  simp only [addedHeap]
  rw [get?_put_ne hxb, get?_put_ne (by omega), get?_put_ne hxb, get?_alloc_lt hx]

theorem addedHeap_get_b {h : Heap} {b e e0 : Nat} {mc : I32} (hb : b < h.size) :
    (addedHeap h b e e0 mc).get? b = some (.obj 3417 (((emptyList mc e0).setIfInBounds 1 (.ref (.addr h.size))).setIfInBounds 2
      (.int (0#32 + 1#32)))) := by
  simp only [addedHeap]
  exact get?_put_self (by simp only [size_put, size_alloc]; omega)

theorem addedHeap_get_arr {h : Heap} {b e e0 : Nat} {mc : I32} (hb : b < h.size) :
    (addedHeap h b e e0 mc).get? h.size = some (.rarr (.cls 0) ((Array.replicate 10 Ref.null).setIfInBounds 0 (.addr e))) := by
  simp only [addedHeap]
  rw [get?_put_ne (by omega)]
  exact get?_put_self (by simp only [size_put, size_alloc]; omega)

theorem hashed_0 (fs : Array Value) (H : I32) : (hashed fs H)[0]? = fs[0]? := by
  unfold hashed; cases decide (H = 0#32) <;> simp [Array.getElem?_setIfInBounds]
theorem hashed_1 (fs : Array Value) (H : I32) : (hashed fs H)[1]? = fs[1]? := by
  unfold hashed; cases decide (H = 0#32) <;> simp [Array.getElem?_setIfInBounds]

/-- **`addHeaderFromString(line)`** on a header line `name: value` and a parser whose map is
    new: the value, cut of the spaces around it, goes in a new list under the name in the map,
    and the parser's `size` grows by the field's (see `grown`).  The line is a `LATIN1` string
    `D`: its first `:` at `idx` (at least 1), before it a name of `tchar`s without capitals,
    after it the value; the value's characters that are kept (`Cut`, from `L` to `E` after the
    colon, `L` at least 1: a space follows the colon) are spaces, tabs or visible. -/
theorem addHeaderFromString_runs (env : Env) {h : Heap} {p m s sva e0 f loc : Nat} {MAX : I32} {S : I64} {mc : I32}
    {pfs mfs : Array Value} {D : Array I32} {idx L E : Nat}
    (hR : FieldReady h e0 f loc MAX)
    (hp : h.get? p = some (.obj 12176 pfs)) (hp4 : pfs[4]? = some (.ref (.addr m))) (hp5 : pfs[5]? = some (.long S))
    (hm : h.get? m = some (.obj 3539 mfs)) (hm2 : mfs[2]? = some (.ref .null)) (hm4 : mfs[4]? = some (.int 0#32))
    (hm5 : mfs[5]? = some (.int mc)) (hm6 : mfs[6]? = some (.int 0#32)) (hmsz : 8 ≤ mfs.size)
    (hs : StrFields h s sva 0#32 D) (hbv : ByteVals D)
    (hcolon : ubyte D idx = 58) (hidx : 1 ≤ idx) (hidxn : idx + 1 < D.size)
    (hname : ∀ i < idx, ubyte D i ∈ tchars ∧ NoCap (ubyte D i))
    (hcut : Cut (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E) (hL : 1 ≤ L)
    (hval : ∀ i, L ≤ i → i < E → vchar (ubyte D (idx + 1 + i)))
    (hok : BitVec.sle MAX 0#32 = true ∨ BitVec.sle (lcmpVal (grown S idx (E - L)) (BitVec.signExtend 64 MAX)) 0#32 = true) :
    ∃ h', Runs (GenHttp.Prog env) (.invoke (.special «addHeaderFromString».id) [.ref (.addr p), .ref (.addr s)] h)
      (.returned none h') ∧ Filed h' h.size p m pfs mfs mc S D idx L E ∧
      h'.statics = h.statics ∧ h'.done = h.done ∧ h'.mirrors = h.mirrors ∧ h.size ≤ h'.size ∧
      (∀ x, x < h.size → x ≠ p → x ≠ m → h'.get? x = h.get? x) ∧ h'.strings = h.strings := by
  have hps := get?_lt hp
  have hms := get?_lt hm
  have npm : p ≠ m := by intro e; rw [e, hm] at hp; cases hp
  have hn := hs.small
  obtain ⟨ws, hws, hw5, Dz, hw6, hDz⟩ := hR.parser
  -- (1) the colon
  have hidx' := colon_at hcolon (by omega) (fun i hi e => colon_not_tchar (e ▸ (hname i hi).1))
  have hio := indexOf_units (strProg_http env) hR.sb.str hs hbv 58#32 (by decide)
  rw [hidx'] at hio
  -- (2) the name
  obtain ⟨hA, hsubA, hfA, frA, hszA, hunA⟩ :=
    Specs.JDKSubstring.substring_runs (subProg_http env) hR.sb hs 0 idx (Or.inr (by omega)) (by omega) (by omega)
  have hsA : StrFields hA s sva 0#32 D := hs.keep (frA.below s (get?_lt (hs.obj.choose_spec.1)))
    (frA.below sva (get?_lt hs.arr))
  have hpA : hA.get? p = some (.obj 12176 pfs) := by rw [frA.below p hps]; exact hp
  have hmA : hA.get? m = some (.obj 3539 mfs) := by rw [frA.below m hms]; exact hm
  have hRA : FieldReady hA e0 f loc MAX := hR.keep hp hm frA.statics frA.done (fun x hx _ _ => frA.below x hx)
  have hNs : (Specs.JDKSubstring.ranged D 0 idx).size = idx := by rw [ranged_size]; omega
  have hNu : ∀ i < idx, ubyte (Specs.JDKSubstring.ranged D 0 idx) i = ubyte D i := by
    intro i hi; rw [ubyte_ranged _ _ _ _ (by omega) (by omega)]; simp
  have hNt : ∀ c ∈ fieldUnits 0#32 (Specs.JDKSubstring.ranged D 0 idx), c ∈ tchars := by
    intro c hc; obtain ⟨i, hi, rfl⟩ := mem_units hc; rw [hNs] at hi; rw [hNu i hi]; exact (hname i hi).1
  have hEmpty := isEmpty_runs env hfA (by omega)
  have hValidN := isValidName_runs env hRA.sb.str hRA.tchar hfA (by omega) hNt
  -- (3) the value
  obtain ⟨hB, hsubB, hfB, frB, hszB, hunB⟩ := substring1_runs env hRA.sb hsA (idx + 1) (by omega) hidxn
  have hpB : hB.get? p = some (.obj 12176 pfs) := by rw [frB.below p (by rw [hszA]; omega)]; exact hpA
  have hmB : hB.get? m = some (.obj 3539 mfs) := by rw [frB.below m (by rw [hszA]; omega)]; exact hmA
  have hRB : FieldReady hB e0 f loc MAX := hRA.keep hpA hmA frB.statics frB.done (fun x hx _ _ => frB.below x hx)
  have hfAB : StrFields hB h.size (h.size + 1) 0#32 (Specs.JDKSubstring.ranged D 0 idx) :=
    hfA.keep (frB.below _ (by rw [hszA]; omega)) (frB.below _ (by rw [hszA]; omega))
  obtain ⟨hC, htrim, hfC, frC, hszC, hunC⟩ := trim_cut env hRB.sb hfB hcut (Or.inl (by omega))
  have hpC : hC.get? p = some (.obj 12176 pfs) := by rw [frC.below p (by rw [hszB, hszA]; omega)]; exact hpB
  have hmC : hC.get? m = some (.obj 3539 mfs) := by rw [frC.below m (by rw [hszB, hszA]; omega)]; exact hmB
  have hRC : FieldReady hC e0 f loc MAX := hRB.keep hpB hmB frC.statics frC.done (fun x hx _ _ => frC.below x hx)
  have hfAC : StrFields hC h.size (h.size + 1) 0#32 (Specs.JDKSubstring.ranged D 0 idx) :=
    hfAB.keep (frC.below _ (by rw [hszB, hszA]; omega)) (frC.below _ (by rw [hszB, hszA]; omega))
  have hunAC : Specs.JDKSubstring.Unhashed hC h.size := by
    obtain ⟨fs, o, r⟩ := hunA
    exact ⟨fs, by rw [frC.below _ (by rw [hszB, hszA]; omega), frB.below _ (by rw [hszA]; omega)]; exact o, r⟩
  have hVs : (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E).size = E - L := by
    rw [ranged_size]
  have hVu : ∀ i < E - L, ubyte (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E) i =
      ubyte D (idx + 1 + (L + i)) := by
    intro i hi
    have hle := hcut.le; rw [ranged_size] at hle
    rw [ubyte_ranged _ _ _ _ hi (by rw [ranged_size]; omega), ubyte_ranged _ _ _ _ (by omega) (by omega)]
  have hVv : ∀ c ∈ fieldUnits 0#32 (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E),
      vchar c := by
    intro c hc; obtain ⟨i, hi, rfl⟩ := mem_units hc; rw [hVs] at hi; rw [hVu i hi]
    exact hval (L + i) (by omega) (by omega)
  have hValidV := isValidValue_runs env hRC.sb.str hRC.vchar hfC hVv
  -- (4) the size; the parser keeps it
  have hszB' : hB.size = h.size + 4 := by rw [hszB, hszA]
  have hszC' : hC.size = h.size + 6 := by rw [hszC, hszB']
  obtain ⟨hD, eD⟩ : ∃ x, x = hC.put p (.obj 12176 (pfs.setIfInBounds 5 (.long (grown S idx (E - L))))) := ⟨_, rfl⟩
  have hpD : hD.get? p = some (.obj 12176 (pfs.setIfInBounds 5 (.long (grown S idx (E - L))))) := by
    rw [eD]; exact get?_put_self (by rw [hszC']; omega)
  have hpD4 : (pfs.setIfInBounds 5 (.long (grown S idx (E - L))))[4]? = some (.ref (.addr m)) := by
    rw [setIf_other (by decide)]; exact hp4
  have hmD : hD.get? m = some (.obj 3539 mfs) := by rw [eD, get?_put_ne (Ne.symm npm)]; exact hmC
  have hsD : hD.statics = h.statics := by rw [eD]; exact frC.statics.trans (frB.statics.trans frA.statics)
  have hdD : hD.done = h.done := by rw [eD]; exact frC.done.trans (frB.done.trans frA.done)
  have hszD : hD.size = h.size + 6 := by rw [eD, size_put, hszC']
  have hRD : FieldReady hD e0 f loc MAX := hRC.keep hpC hmC (by rw [eD]; rfl) (by rw [eD]; rfl)
    (fun x _ hxp _ => by rw [eD, get?_put_ne hxp])
  have hfAD : StrFields hD h.size (h.size + 1) 0#32 (Specs.JDKSubstring.ranged D 0 idx) :=
    hfAC.keep (by rw [eD, get?_put_ne (by omega)]) (by rw [eD, get?_put_ne (by omega)])
  have hfCD : StrFields hD hB.size (hB.size + 1) 0#32
      (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E) :=
    hfC.keep (by rw [eD, get?_put_ne (by rw [hszB']; omega)]) (by rw [eD, get?_put_ne (by rw [hszB']; omega)])
  obtain ⟨nfs, hnobj, hn2, hn3⟩ : Specs.JDKSubstring.Unhashed hD h.size := by
    obtain ⟨fs, o, r⟩ := hunAC; exact ⟨fs, by rw [eD, get?_put_ne (by omega)]; exact o, r⟩
  -- (5) the name in lower case is the name; the lambda's object
  have hNoCap : ∀ i < (Specs.JDKSubstring.ranged D 0 idx).size, NoCap (ubyte (Specs.JDKSubstring.ranged D 0 idx) i) := by
    intro i hi; rw [hNs] at hi; rw [hNu i hi]; exact (hname i hi).2
  have hlow := toLowerCase_same (loc := loc) env hRD.sb.str hRD.lower hfAD hNoCap
  obtain ⟨lvs, ffs, hl, hl0, hfo⟩ := hRD.lam
  have hmake := make_cached env hl hl0
  -- (6) the map
  have hP12 : hD.started 12176 = true := by
    rw [started_of hsD hdD]; simp [Heap.started, hws]
  obtain ⟨hE, hcia, hEm, hEtab, hEL, hEN, hEname, hEkeep, hEs, hEst, hEd, hEmi, hEstr⟩ :=
    computeIfAbsent_new env hRD.sb.str hRD.arrays hRD.byte hRD.hashMap hRD.node hP12 hRD.list hfAD hnobj hn2 hn3
      hmD hm2 hm4 hm5 hm6 hmsz hfo _ rfl
  -- (7) the value into the new list
  obtain ⟨vfs, hvobj, _⟩ := hfCD.obj
  have hvE : hE.get? hB.size = some (.obj 1 vfs) := by
    rw [hEkeep _ (by rw [hszD, hszB']; omega) (by rw [hszB']; omega) (by rw [hszB']; omega)]; exact hvobj
  have hLE : ListReady hE e0 := by
    obtain ⟨lws, hlw, hlw3, he0⟩ := hRD.list
    have he0s := get?_lt he0
    refine ⟨lws, by simp only [Heap.staticsOf?, hEst] at hlw ⊢; exact hlw, hlw3, ?_⟩
    rw [hEkeep _ he0s (by intro e; rw [e, hmD] at he0; cases he0) (by intro e; rw [e, hnobj] at he0; cases he0)]
    exact he0
  have hMathE : hE.started 2251 = true := by rw [started_of hEst hEd]; exact hRD.sb.math
  have hadd := add_empty env hLE hMathE (b := hD.size + 1) (mc := 0#32) (by rw [hEL]; rfl) hvE
  -- the run
  have hFiled : Filed (addedHeap (hE.put (hD.size + 1) (.obj 3417 (emptyList (0#32 + 1#32) e0))) (hD.size + 1) hB.size e0
      (0#32 + 1#32)) h.size p m pfs mfs mc S D idx L E := by
    have hEs' : hE.size = h.size + 9 := by rw [hEs, hszD]
    have hE's : (hE.put (hD.size + 1) (.obj 3417 (emptyList (0#32 + 1#32) e0))).size = h.size + 9 := by rw [size_put, hEs']
    have hLs : hD.size + 1 < (hE.put (hD.size + 1) (.obj 3417 (emptyList (0#32 + 1#32) e0))).size := by rw [hE's, hszD]; omega
    -- what the last steps leave alone: below `hE.size`, but the list
    have keepF : ∀ x, x < hE.size → x ≠ hD.size + 1 →
        (addedHeap (hE.put (hD.size + 1) (.obj 3417 (emptyList (0#32 + 1#32) e0))) (hD.size + 1) hB.size e0
          (0#32 + 1#32)).get? x = hE.get? x := by
      intro x hx hxL
      rw [addedHeap_get_ne hxL (by rw [size_put]; exact hx), get?_put_ne hxL]
    have keepD : ∀ x, x < hD.size → x ≠ m → x ≠ h.size →
        (addedHeap (hE.put (hD.size + 1) (.obj 3417 (emptyList (0#32 + 1#32) e0))) (hD.size + 1) hB.size e0
          (0#32 + 1#32)).get? x = hD.get? x := by
      intro x hx hxm hxn
      rw [keepF x (by rw [hEs]; omega) (by omega), hEkeep x hx hxm hxn]
    have hNl : lineFrom (Specs.JDKSubstring.ranged D 0 idx) 0 (Specs.JDKSubstring.ranged D 0 idx).size = lineFrom D 0 idx := by
      rw [hNs]; simp only [lineFrom]; apply List.map_congr_left; intro i hi
      simp only [List.mem_range] at hi; simp only [Nat.zero_add]; exact hNu i hi
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [keepD p (by rw [hszD]; omega) npm (by omega)]; exact hpD
    · rw [keepF m (by rw [hEs']; omega) (by rw [hszD]; omega), hEm, hszD]
    · rw [keepF _ (by rw [hEs']; omega) (by rw [hszD]; omega), ← hszD, hEtab, hNl, hszD]
    · rw [show h.size + 8 = hD.size + 2 by rw [hszD], keepF _ (by rw [hEs']; omega) (by omega), hEN, hNl, hszD]
    · obtain ⟨fs, hfo, hf0, hf1⟩ := hfAD.obj
      rw [hnobj] at hfo; cases hfo
      refine ⟨⟨hashed nfs (hashFrom 0#32 (lineFrom (Specs.JDKSubstring.ranged D 0 idx) 0
        (Specs.JDKSubstring.ranged D 0 idx).size)), ?_, by rw [hashed_0]; exact hf0, by rw [hashed_1]; exact hf1⟩,
        ?_, hfAD.coder01, hfAD.small, hfAD.even⟩
      · rw [keepF _ (by rw [hEs']; omega) (by rw [hszD]; omega)]; exact hEname
      · rw [keepD _ (by rw [hszD]; omega) (by omega) (by omega)]; exact hfAD.arr
    · rw [show h.size + 7 = hD.size + 1 by rw [hszD], addedHeap_get_b hLs, hE's]; rfl
    · rw [show h.size + 9 = (hE.put (hD.size + 1) (.obj 3417 (emptyList (0#32 + 1#32) e0))).size by rw [hE's],
        addedHeap_get_arr hLs, hszB']
    · rw [show h.size + 4 = hB.size by rw [hszB'], show h.size + 5 = hB.size + 1 by rw [hszB']]
      refine hfCD.keep ?_ ?_
      · rw [keepD _ (by rw [hszD, hszB']; omega) (by rw [hszB']; omega) (by rw [hszB']; omega)]
      · rw [keepD _ (by rw [hszD, hszB']; omega) (by rw [hszB']; omega) (by rw [hszB']; omega)]
  have hEs'' : hE.size = h.size + 9 := by rw [hEs, hszD]
  refine ⟨addedHeap (hE.put (hD.size + 1) (.obj 3417 (emptyList (0#32 + 1#32) e0))) (hD.size + 1) hB.size e0 (0#32 + 1#32),
    runs_special («addHeaderFromString».at_prog env) rfl ((«addHeaderFromString».correct _ _ _ h _).2 ?_), hFiled,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left
  · simp only [addedHeap]; show hE.statics = h.statics; rw [hEst, hsD]
  · simp only [addedHeap]; show hE.done = h.done; rw [hEd, hdD]
  · simp only [addedHeap]; show hE.mirrors = h.mirrors
    rw [hEmi, eD]; show hC.mirrors = h.mirrors; rw [frC.mirrors, frB.mirrors, frA.mirrors]
  · simp only [addedHeap, size_put, size_alloc]; omega
  · intro x hx hxp hxm
    rw [addedHeap_get_ne (by rw [hszD]; omega) (by rw [size_put]; omega), get?_put_ne (by rw [hszD]; omega),
      hEkeep x (by rw [hszD]; omega) hxm (by omega), eD, get?_put_ne hxp, frC.below x (by rw [hszB']; omega),
      frB.below x (by rw [hszA]; omega), frA.below x hx]
  · simp only [addedHeap]; show hE.strings = h.strings
    rw [hEstr, eD]; show hC.strings = h.strings; rw [frC.strings, frB.strings, frA.strings]
  simp only [AReaches, «addHeaderFromString».step, «addHeaderFromString».step_b0]
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hws])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hws, hw6, RetTy.proj, noassert hDz, Bool.cond_true]
  refine ARun.jump ?_
  simp only [«addHeaderFromString».step, «addHeaderFromString».step_b10]
  refine ARun.callRet hio rfl ?_
  have hni : decide (indexResult (some idx) = (-1#32 : I32)) = false := by
    apply decide_eq_false; simp only [indexResult]; intro e
    have := congrArg BitVec.toNat e; simp [BitVec.toNat_ofNat] at this; omega
  rw [hni]
  simp only [Bool.not_false, Bool.cond_true, indexResult]
  refine ARun.jump ?_
  simp only [«addHeaderFromString».step, «addHeaderFromString».step_b18]
  refine ARun.callRet (show Runs _ (.invoke _ [_, .int (BitVec.ofNat 32 0), _] h) _ from hsubA) rfl ?_
  refine ARun.callRet hEmpty rfl ?_
  simp only [decide_true, Bool.cond_true]
  refine ARun.jump ?_
  simp only [«addHeaderFromString».step, «addHeaderFromString».step_b27]
  refine ARun.callRet hValidN rfl ?_
  simp only [show decide ((1#32 : I32) = 0#32) = false by decide, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [«addHeaderFromString».step, «addHeaderFromString».step_b40, Specs.JDKBuffer.ofNat_add]
  refine ARun.callRet hsubB rfl ?_
  rw [hszA]
  refine ARun.callRet (show Runs _ (.invoke _ [.ref (.addr (h.size + 2))] hB) _ by rw [← hszA]; exact htrim) rfl ?_
  rw [hszB']
  refine ARun.callRet (show Calls _ _ _ [.ref (.addr (h.size + 4))] hC _ by rw [← hszB']; exact hValidV) rfl ?_
  simp only [show decide ((1#32 : I32) = 0#32) = false by decide, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  have hlenN := length_runs (strProg_http env) hRC.sb.str hfAC
  rw [show (fieldUnits 0#32 (Specs.JDKSubstring.ranged D 0 idx)).length = idx by
    rw [fieldUnits_length (Or.inl rfl)]; simpa using hNs] at hlenN
  have hfC' := hfC; rw [hszB'] at hfC'
  have hlenV := length_runs (strProg_http env) hRC.sb.str hfC'
  rw [show (fieldUnits 0#32 (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E)).length = E - L by
    rw [fieldUnits_length (Or.inl rfl)]; simpa using hVs] at hlenV
  have hwsC : hC.staticsOf? 12176 = some ws := by
    simp only [Heap.staticsOf?, frC.statics, frB.statics, frA.statics]; exact hws
  simp only [«addHeaderFromString».step, «addHeaderFromString».step_b64, Heap.withField, Heap.withObj, hpC, hp5, RetTy.proj]
  refine ARun.callRet hlenN rfl ?_
  refine ARun.callRet hlenV rfl ?_
  refine ARun.callRet (newSize_runs env hwsC hw5 hok) rfl ?_
  simp only [Heap.withObj, hpC]
  rw [← eD]
  simp only [Heap.withField, Heap.withObj, hpD, hpD4, RetTy.proj]
  obtain ⟨cs, hcs, hcs15⟩ := hRD.locale
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hcs])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hcs, hcs15, RetTy.proj]
  refine ARun.callRet hlow rfl ?_
  refine ARun.callRet hmake rfl ?_
  refine ARun.callRet hcia rfl ?_
  simp only [Heap.withAssignable, Heap.tyOf?, hEL, show (GenHttp.Prog env).subTy (.cls 3417) (.cls 3622) = true from rfl,
    Bool.cond_true]
  rw [hszB'] at hadd
  exact ARun.callRet hadd rfl ARun.halt

end Specs.HttpHeaderAdd
