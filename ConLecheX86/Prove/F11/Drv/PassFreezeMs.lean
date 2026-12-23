import ConLecheX86.Prove.F11.Drv.PassFreeze

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Drv.PassFreeze

open ConLecheX86.Prove.F11.Drv

variable [XHost]

/-! ## (b2) The classes' TMAJ array and what `ib_class_majors` left, frozen -/

section MsFreeze

open ConLecheX86.Prove.F11.G4T.IbTargetMajorOf (MajRest)

namespace MsF

/-- Chunks, and the rest of the bytes given up. -/
abbrev CA (Φ : RO → Dgen.RO32 → Prop) : SepProp := Chunks Φ ∗ anyHeap

theorem CA.mono {Φ Ψ : RO → Dgen.RO32 → Prop} (hΦ : ∀ R R32, Φ R R32 → Ψ R R32) : CA Φ ⊢ CA Ψ :=
  sepConj_mono_left (Chunks.mono hΦ)

theorem CA.join {Φ1 Φ2 : RO → Dgen.RO32 → Prop} :
    CA Φ1 ∗ CA Φ2 ⊢ CA (fun R R32 => Φ1 R R32 ∧ Φ2 R R32) := by
  have e : (CA Φ1 ∗ CA Φ2) = ((Chunks Φ1 ∗ Chunks Φ2) ∗ (anyHeap ∗ anyHeap)) := by
    unfold CA; ac_rfl
  rw [e]
  exact sepConj_mono Chunks.join (sepConj_anyHeap _)

theorem CA.drop (P : SepProp) : P ⊢ CA (fun _ _ => True) := fun h hh =>
  sepConj_mono Chunks.emp (entails_anyHeap P) h (by rw [emp_sepConj]; exact hh)

theorem CA.of_chunks {Φ : RO → Dgen.RO32 → Prop} : Chunks Φ ⊢ CA Φ := fun h hh =>
  sepConj_mono_right (entails_anyHeap SepProp.emp) h (by rw [sepConj_emp]; exact hh)

theorem frzWordsDrop (a : BitVec 64) (ws : List (BitVec 64)) :
    NestSt.Freezes (a ↦₆₄* ws) (CA (fun _ _ => True)) :=
  (NestSt.Freezes.words64 a ws).mono (CA.drop _)

omit [XHost] in
theorem frzMem (a : BitVec 64) (n : Nat) : NestSt.Freezes (memRegion a n) anyHeap := by
  rintro h ⟨f, hf⟩
  have e : h = regionHeap a n f := hf
  subst e
  exact ⟨Lend.Plain.of_mapped rfl, trivial⟩

theorem frzMemDrop (a : BitVec 64) (n : Nat) : NestSt.Freezes (memRegion a n) (CA (fun _ _ => True)) :=
  (frzMem a n).mono (CA.drop _)

theorem rdIn {lo hi a : BitVec 64} {n : Nat} (hwr : WrOK lo (hi.toNat - lo.toNat))
    (h1 : lo.toNat ≤ a.toNat) (h2 : a.toNat + n ≤ hi.toNat) : RdOK a n := by
  refine RdOK.within_wr hwr ?_
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr h1)]
  omega

/-- A read-only u32 run is one u32 chunk. -/
theorem chunk32 {a : BitVec 64} {vs : List (BitVec 32)} (hr : RdOK a (4 * vs.length)) :
    ConLecheX86.Prove.F9.pointsToWords32RO a vs ⊢ Chunks (fun _ R32 => (a, vs) ∈ R32) := by
  intro h hh
  refine Chunks.intro [] [(a, vs)] trivial ⟨hr, trivial⟩
    (fun _ _ _ hs => hs _ (List.mem_singleton_self _)) h ?_
  simp only [ROCells, Dgen.ROCells32, sepConj_emp, emp_sepConj]
  exact hh

/-- The empty chunk at 0 (what `InRO R 0 []` reads: a TMAJ of `ib_class_majors` has no NFS cells). -/
theorem chunk0 : SepProp.emp ⊢ Chunks (fun R _ => ((0#64 : BitVec 64), ([] : List (BitVec 64))) ∈ R) := by
  intro h hh
  refine Chunks.intro [((0#64 : BitVec 64), ([] : List (BitVec 64)))] [] ⟨fun j hj => absurd hj (by simp), trivial⟩
    trivial (fun R _ hs _ => hs _ (List.mem_singleton_self _)) h ?_
  simp only [ROCells, Dgen.ROCells32, pointsToWords64RO_nil, sepConj_emp]
  exact hh

omit [XHost] in
theorem inRO_sub {R : RO} {a : BitVec 64} {x : List (BitVec 64)} (h : InRO R a x) (o n : Nat)
    (hn : o + n ≤ x.length) : InRO R (a + BitVec.ofNat 64 (8 * o)) ((x.drop o).take n) := by
  obtain ⟨c, hc, o', rfl, h2, h3⟩ := h
  refine ⟨c, hc, o' + o, ?_, ?_, ?_⟩
  · rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.mul_add]
  · simp only [List.length_take, List.length_drop]
    omega
  · have hl : ((x.drop o).take n).length = n := by simp only [List.length_take, List.length_drop]; omega
    rw [hl]
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop]; omega
    · intro j h1 h2
      simp only [List.length_take, List.length_drop] at h1 h2
      simp only [List.getElem_take, List.getElem_drop]
      rw [List.getElem_of_eq h3 (show o + j < x.length by omega)]
      simp only [List.getElem_take, List.getElem_drop, Nat.add_assoc]

omit [XHost] in
theorem u32In_take {R32 : Dgen.RO32} {a : BitVec 64} {hs : List Handle} (h : Dgen.U32In R32 a hs) (n : Nat) :
    Dgen.U32In R32 a (hs.take n) := by
  obtain ⟨ws, ⟨c, hc, o, ha, hl, hw⟩, hm⟩ := h
  refine ⟨ws.take n, ⟨c, hc, o, ha, ?_, ?_⟩, ?_⟩
  · simp only [List.length_take]; omega
  · rw [List.length_take]
    conv => lhs; rw [hw]
    rw [List.take_take]
  · rw [← hm, List.map_take]

omit [XHost] in
theorem getD_slice (w : List (BitVec 64)) (o n k : Nat) (hk : k < n) :
    ((w.drop o).take n).getD k 0#64 = w.getD (o + k) 0#64 := by
  simp [List.getD_eq_getElem?_getD, hk, List.getElem?_drop]

omit [XHost] in
/-- Element `j` of member `t`'s group in a flattened list of groups. -/
theorem flat_idx {α : Type} : ∀ (L : List (List α)) (t : Nat) (ht : t < L.length),
    ((L.take t).map List.length).sum + L[t].length ≤ L.flatten.length ∧
      ∀ j, j < L[t].length → L.flatten[((L.take t).map List.length).sum + j]? = L[t][j]?
  | [], _, ht => absurd ht (by simp)
  | l :: L, 0, _ => by
    refine ⟨by simp, fun j hj => ?_⟩
    simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.flatten_cons,
      List.getElem_cons_zero]
    rw [List.getElem?_append_left (by simpa using hj)]
  | l :: L, t + 1, ht => by
    have ht' : t < L.length := by simpa using ht
    obtain ⟨h1, h2⟩ := flat_idx L t ht'
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatten_cons, List.getElem_cons_succ,
      List.length_append]
    refine ⟨by omega, fun j hj => ?_⟩
    rw [List.getElem?_append_right (by omega)]
    rw [show l.length + ((L.take t).map List.length).sum + j - l.length =
      ((L.take t).map List.length).sum + j by omega]
    exact h2 j hj

omit [XHost] in
/-- **Member `t`'s CS entries are a run of the SHAPE's CS words**, with their LPS lists (from `GShape`). -/
theorem cs_slice {R : RO} {b : Blk} {pa : BitVec 64} {p : BlockShape} {lv : Handle} {block : List CInfoH}
    {hdr mw cwS rwS : List (BitVec 64)} (hG : Dgen.GShape R b pa p lv block hdr mw cwS rwS) {t : Nat}
    {m : MemberShape} (hm : p.members[t]? = some m) {cs : List (CValH × Nat)} (hcs : cs = m.ctors) :
    ∃ cw, InRO R (shCtors hdr + BitVec.ofNat 64 (24 * (msCtor0 mw t).toNat)) cw ∧ CsRep cs cw ∧
      ∀ j (hj : j < cs.length), Dgen.LpsBoth R b (csLps cw j) (cs[j]).1.levelParams := by
  subst hcs
  obtain ⟨ht, hmt⟩ := List.getElem?_eq_some_iff.mp hm
  have hc0 := (hG.mem t ht).ctor0
  have hLt : t < (p.members.map (·.ctors)).length := by simpa using ht
  obtain ⟨hle, hidx⟩ := flat_idx (p.members.map (·.ctors)) t hLt
  have hLget : (p.members.map (·.ctors))[t] = m.ctors := by simp [hmt]
  have hsum : (((p.members.map (·.ctors)).take t).map List.length).sum = (msCtor0 mw t).toNat := by
    rw [hc0, ← List.map_take, List.map_map]; rfl
  have hall : p.allCtors = (p.members.map (·.ctors)).flatten := rfl
  rw [hsum, hLget, ← hall] at hle
  have hidx' : ∀ j, j < m.ctors.length → p.allCtors[(msCtor0 mw t).toNat + j]? = m.ctors[j]? := by
    intro j hj
    have := hidx j (by rw [hLget]; exact hj)
    rw [hsum, ← hall] at this
    rw [this]
    simp only [hLget]
  have hcw := hG.cs
  have hlenS : cwS.length = 3 * p.allCtors.length := hcw.1
  have hget : ∀ j (hj : j < m.ctors.length) (h1 : (msCtor0 mw t).toNat + j < p.allCtors.length),
      p.allCtors[(msCtor0 mw t).toNat + j] = m.ctors[j] := by
    intro j hj h1
    have := hidx' j hj
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem hj] at this
    exact Option.some.inj this
  refine ⟨(cwS.drop (3 * (msCtor0 mw t).toNat)).take (3 * m.ctors.length), ?_, ⟨?_, fun j hj => ?_⟩, fun j hj => ?_⟩
  · have := inRO_sub hG.cwIn (3 * (msCtor0 mw t).toNat) (3 * m.ctors.length) (by omega)
    rwa [show 8 * (3 * (msCtor0 mw t).toNat) = 24 * (msCtor0 mw t).toNat by omega] at this
  · simp only [List.length_take, List.length_drop]; omega
  · have h1 : (msCtor0 mw t).toNat + j < p.allCtors.length := by omega
    obtain ⟨e1, e2, e3⟩ := hcw.2 _ h1
    rw [hget j hj h1] at e1 e2 e3
    have g1 : ((cwS.drop (3 * (msCtor0 mw t).toNat)).take (3 * m.ctors.length)).getD (3 * j) 0#64 =
        cwS.getD (3 * ((msCtor0 mw t).toNat + j)) 0#64 := by
      rw [getD_slice _ _ _ _ (by omega)]; congr 1; omega
    have g2 : ((cwS.drop (3 * (msCtor0 mw t).toNat)).take (3 * m.ctors.length)).getD (3 * j + 1) 0#64 =
        cwS.getD (3 * ((msCtor0 mw t).toNat + j) + 1) 0#64 := by
      rw [getD_slice _ _ _ _ (by omega)]; congr 1; omega
    refine ⟨?_, ?_, ?_⟩
    · show (BitVec.setWidth 32 (((cwS.drop (3 * (msCtor0 mw t).toNat)).take (3 * m.ctors.length)).getD (3 * j)
        0#64)).toNat = _
      rw [g1]; exact e1
    · show (BitVec.setWidth 32 (((cwS.drop (3 * (msCtor0 mw t).toNat)).take (3 * m.ctors.length)).getD (3 * j)
        0#64 >>> 32)).toNat = _
      rw [g1]; exact e2
    · show (BitVec.setWidth 32 (((cwS.drop (3 * (msCtor0 mw t).toNat)).take (3 * m.ctors.length)).getD
        (3 * j + 1) 0#64)).toNat = _
      rw [g2]; exact e3
  · have h1 : (msCtor0 mw t).toNat + j < p.allCtors.length := by omega
    have e := hG.csLps _ h1
    rw [hget j hj h1] at e
    have g3 : ((cwS.drop (3 * (msCtor0 mw t).toNat)).take (3 * m.ctors.length)).getD (3 * j + 2) 0#64 =
        cwS.getD (3 * ((msCtor0 mw t).toNat + j) + 2) 0#64 := by
      rw [getD_slice _ _ _ _ (by omega)]; congr 1; omega
    show Dgen.LpsBoth R b (((cwS.drop (3 * (msCtor0 mw t).toNat)).take (3 * m.ctors.length)).getD (3 * j + 2)
      0#64) _
    rw [g3]; exact e

omit [XHost] in
theorem flat8 : ∀ (tms : List (List (BitVec 64))), (∀ tm ∈ tms, tm.length = 8) →
    tms.flatten.length = 8 * tms.length ∧ ∀ c (hc : c < tms.length), (tms.flatten.drop (8 * c)).take 8 = tms[c]
  | [], _ => by simp
  | tm :: tms, h => by
    have h0 : tm.length = 8 := h tm (by simp)
    obtain ⟨hl, hs⟩ := flat8 tms (fun t ht => h t (by simp [ht]))
    refine ⟨by simp [hl, h0]; omega, fun c hc => ?_⟩
    cases c with
    | zero =>
      simp only [List.flatten_cons, Nat.mul_zero, List.drop_zero, List.getElem_cons_zero]
      rw [show (8 : Nat) = tm.length from h0.symm, List.take_left]
    | succ c =>
      simp only [List.flatten_cons, List.getElem_cons_succ]
      rw [show 8 * (c + 1) = tm.length + 8 * c by omega, ← List.drop_drop, List.drop_left]
      exact hs c (by simpa using hc)

/-- What a class's TMAJ (made by `ib_target_major_of`) and its lists give, beside its 8 words. -/
def MsK (x : G4.P4.MjA) (b : Blk) (R : RO) (R32 : Dgen.RO32) (v : TargetMajor) (tm : List (BitVec 64)) : Prop :=
  (∃ lv block cwS rwS, Dgen.GShape R b x.pA x.p lv block x.hdr x.mw cwS rwS) → Dgen.U32In R32 x.L x.params →
    Dgen.U32In R32 (tmDs tm) v.ds ∧ ∃ cw, InRO R (tmCtors tm) cw ∧ CsRep v.ctors cw ∧
      (∀ j (hj : j < v.ctors.length), v.member.isSome → Dgen.LpsBoth R b (csLps cw j) (v.ctors[j]).1.levelParams) ∧
      ∀ j (hj : j < v.ctors.length), v.member.isNone → Nest.LpsEnv x.E (csLps cw j) (v.ctors[j]).1.levelParams

/-- One class's facts: its TMAJ words and `MsK`. -/
def MsC (x : G4.P4.MjA) (b : Blk) (R : RO) (R32 : Dgen.RO32) (v : TargetMajor) (tm : List (BitVec 64)) : Prop :=
  TmOK v tm ∧ tmPfvs tm = x.L ∧ tmNfs tm = 0#64 ∧ v.pfvs = x.params ∧ v.nfs = [] ∧ MsK x b R R32 v tm

/-- **A TMAJ's lists frozen** (`MajRest`): a member class's facts are pure; a non-member class's ds list is a u32
chunk and its CTS array a chunk. -/
theorem rest_freeze (x : G4.P4.MjA) (b : Blk) {lo hi : BitVec 64} (hwr : WrOK lo (hi.toNat - lo.toNat))
    (v : TargetMajor) (tm : List (BitVec 64)) (r q : BitVec 64) (hr : lo.toNat ≤ r.toNat)
    (hq : q.toNat ≤ hi.toNat) :
    NestSt.Freezes (MajRest (x.ma 0) v tm r q) (CA (fun R R32 => MsK x b R R32 v tm)) := by
  unfold MajRest
  split
  · rename_i t hm
    refine (NestSt.Freezes.pure _).mono ?_
    intro h hh
    have hφ := hh.2
    refine CA.mono ?_ h (CA.drop _ h hh)
    intro R R32 _ hG hU
    obtain ⟨-, m, hms, hct, hds, htd, htc⟩ := hφ
    simp only [G4.P4.MjA.ma] at hms hct hds htd htc
    obtain ⟨lv, block, cwS, rwS, hG⟩ := hG
    obtain ⟨cw, hcw, hcs, hl⟩ := cs_slice hG hms hct
    refine ⟨by rw [htd, hds]; exact u32In_take hU _, cw, by rw [htc]; exact hcw, hcs, fun j hj _ => hl j hj,
      fun j hj hn => by simp [hm] at hn⟩
  · rename_i hm
    intro h hh
    obtain ⟨avs, hh⟩ := hh
    obtain ⟨c, hh⟩ := hh
    dsimp only at hh
    rw [pure_sepConj] at hh
    obtain ⟨⟨hds, htd, htc, hrc⟩, hh⟩ := hh
    obtain ⟨h1, h2, hd, hu, hI, hC⟩ := hh
    obtain ⟨cw, hC⟩ := hC
    dsimp only at hC
    rw [pure_sepConj] at hC
    obtain ⟨⟨hcs, hloc, hc1, hc2⟩, hC⟩ := hC
    have hrI : RdOK r (4 * avs.length) := rdIn hwr hr (by omega)
    have hrC : RdOK c (8 * (BitVec.ofNat 64 v.ctors.length :: cw).length) :=
      rdIn hwr (by omega) (by simp only [List.length_cons]; omega)
    have := ((NestSt.Freezes.words32 r avs).mono (entails_trans (chunk32 hrI) CA.of_chunks)).sepConj
      ((frzMemDrop (r + BitVec.ofNat 64 (4 * avs.length))
          (c.toNat - (r + BitVec.ofNat 64 (4 * avs.length)).toNat)).sepConj
        (((NestSt.Freezes.words64 c (BitVec.ofNat 64 v.ctors.length :: cw)).mono
          (entails_trans (chunk64 hrC) CA.of_chunks)).sepConj
          (frzMemDrop (c + BitVec.ofNat 64 (8 + 8 * cw.length)) (q.toNat - (c.toNat + 8 + 8 * cw.length)))))
      h ⟨h1, h2, hd, hu, hI, hC⟩
    refine ⟨this.1, ?_⟩
    have J := entails_trans (sepConj_mono_right (sepConj_mono_right CA.join))
      (entails_trans (sepConj_mono_right CA.join) CA.join) _ this.2
    refine CA.mono ?_ _ J
    rintro R R32 ⟨hm32, -, hmC, -⟩ _ _
    refine ⟨?_, cw, ?_, hcs, fun j hj hs => ?_, fun j hj _ => hloc j hj⟩
    · rw [htd, hds]
      exact u32In_take ⟨avs, ⟨(r, avs), hm32, 0, by simp, by simp, by simp⟩, rfl⟩ _
    · rw [htc]
      exact ⟨(c, BitVec.ofNat 64 v.ctors.length :: cw), hmC, 1, by simp,
        by simp only [List.length_cons]; omega, by simp⟩
    · rw [hm] at hs
      exact absurd hs (by decide)

omit [XHost] in
/-- **`majSegs`' pure facts**: one TMAJ per class, each 8 words, the start below the end. -/
theorem segs_facts (x : G4.P4.MjA) : ∀ (ms : List TargetMajor) (tms : List (List (BitVec 64))) (r r' : BitVec 64)
    (h : Heap), (G4.P4.majSegs x ms tms r r').holds h →
    tms.length = ms.length ∧ (∀ tm ∈ tms, tm.length = 8) ∧ r.toNat ≤ r'.toNat
  | [], [], r, r', h, hh => by
    simp only [G4.P4.majSegs] at hh
    exact ⟨rfl, by simp, by rw [hh.2]; exact Nat.le_refl _⟩
  | v :: vs, tm :: tms, r, r', h, hh => by
    simp only [G4.P4.majSegs] at hh
    obtain ⟨q, hh⟩ := hh
    obtain ⟨q2, hh⟩ := hh
    dsimp only at hh
    rw [pure_sepConj] at hh
    obtain ⟨⟨hok, -, -, -, -, hrq, hqq⟩, hh⟩ := hh
    obtain ⟨h1, h2, -, -, -, hh2⟩ := hh
    obtain ⟨h3, h4, -, -, -, hh4⟩ := hh2
    obtain ⟨h5, h6, -, -, -, hh6⟩ := hh4
    obtain ⟨hl, h8, hle⟩ := segs_facts x vs tms q2 r' h6 hh6
    refine ⟨by simp [hl], ?_, by omega⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hok.len
    · exact h8 t ht
  | [], _ :: _, r, r', h, hh => by simp only [G4.P4.majSegs] at hh; exact hh.2.elim
  | _ :: _, [], r, r', h, hh => by simp only [G4.P4.majSegs] at hh; exact hh.2.elim

/-- **`majSegs` frozen**: every class's facts (`MsC`) at its TMAJ words. -/
theorem segs_freeze (x : G4.P4.MjA) (b : Blk) {lo hi r' : BitVec 64} (hwr : WrOK lo (hi.toNat - lo.toNat))
    (hhi : r'.toNat ≤ hi.toNat) : ∀ (ms : List TargetMajor) (tms : List (List (BitVec 64))) (r : BitVec 64),
    lo.toNat ≤ r.toNat →
    NestSt.Freezes (G4.P4.majSegs x ms tms r r')
      (CA (fun R R32 => ∀ c (hc : c < ms.length) (hc' : c < tms.length), MsC x b R R32 ms[c] tms[c]))
  | [], [], r, _ => by
    simp only [G4.P4.majSegs]
    exact (NestSt.Freezes.pure _).mono
      (entails_trans (CA.drop _) (CA.mono (fun _ _ _ c hc => absurd hc (Nat.not_lt_zero _))))
  | v :: vs, tm :: tms, r, hr => by
    intro h hh
    simp only [G4.P4.majSegs] at hh
    obtain ⟨q, hh⟩ := hh
    obtain ⟨q2, hh⟩ := hh
    dsimp only at hh
    rw [pure_sepConj] at hh
    obtain ⟨⟨hok, hpf, hnf, hpv, hnv, hrq, hqq⟩, hh⟩ := hh
    obtain ⟨h1, h234, hd1, hu1, hT, hh2⟩ := hh
    obtain ⟨h2, h34, hd2, hu2, hM, hh3⟩ := hh2
    obtain ⟨h3, h4, hd3, hu3, hQ, hS⟩ := hh3
    have hq2r := (segs_facts x vs tms q2 r' h4 hS).2.2
    have h64 : (r + 64#64).toNat = r.toNat + 64 := by
      rw [BitVec.toNat_add]
      have := q.isLt
      simp only [BitVec.toNat_ofNat]
      omega
    have := ((frzWordsDrop r tm).sepConj ((rest_freeze x b hwr v tm (r + 64#64) q (by omega) (by omega)).sepConj
      ((frzMemDrop q (q2.toNat - q.toNat)).sepConj (segs_freeze x b hwr hhi vs tms q2 (by omega)))))
      h ⟨h1, h234, hd1, hu1, hT, h2, h34, hd2, hu2, hM, h3, h4, hd3, hu3, hQ, hS⟩
    refine ⟨this.1, ?_⟩
    have J := entails_trans (sepConj_mono_right (sepConj_mono_right CA.join))
      (entails_trans (sepConj_mono_right CA.join) CA.join) _ this.2
    refine CA.mono ?_ _ J
    rintro R R32 ⟨-, hK0, -, hTl⟩ c hc hc'
    cases c with
    | zero => exact ⟨hok, hpf, hnf, hpv, hnv, hK0⟩
    | succ c => exact hTl c (by simpa using hc) (by simpa using hc')
  | [], _ :: _, r, _ => by
    simp only [G4.P4.majSegs]
    intro h hh; exact hh.2.elim
  | _ :: _, [], r, _ => by
    simp only [G4.P4.majSegs]
    intro h hh; exact hh.2.elim

end MsF

open MsF in
/-- **(b2) The classes' TMAJ array frozen**. -/
theorem ms_freeze (x : G4.P4.MjA) (b : Blk) {ms : List TargetMajor} {tms : List (List (BitVec 64))}
    {lo hi r' : BitVec 64}
    (hwr : WrOK lo (hi.toNat - lo.toNat)) (hlo : lo.toNat ≤ x.O.toNat) (hhi : r'.toNat ≤ hi.toNat)
    (hOe : x.O.toNat + 64 * x.keys.length ≤ r'.toNat)
    (htl : tms.length = x.keys.length) (hml : ms.length = x.keys.length) :
    NestSt.Freezes (pointsToWords64 x.O tms.flatten ∗
        G4.P4.majSegs x ms tms (x.O + BitVec.ofNat 64 (64 * x.keys.length)) r')
      (Chunks (fun R R32 => (∃ lv block cwS rwS, Dgen.GShape R b x.pA x.p lv block x.hdr x.mw cwS rwS) →
        Dgen.U32In R32 x.L x.params → Dgen.GMs R R32 b x.E x.O ms) ∗ anyHeap) := by
  intro h hh
  obtain ⟨h1, h2, hd, hu, hA, hS⟩ := hh
  obtain ⟨hl, h8, -⟩ := segs_facts x ms tms _ r' h2 hS
  obtain ⟨hfl, hsl⟩ := flat8 tms h8
  have hst : (x.O + BitVec.ofNat 64 (64 * x.keys.length)).toNat = x.O.toNat + 64 * x.keys.length := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := r'.isLt
    rw [Nat.mod_eq_of_lt (a := 64 * x.keys.length) (by omega), Nat.mod_eq_of_lt (by omega)]
  have hrd : RdOK x.O (8 * tms.flatten.length) := rdIn hwr hlo (by rw [hfl, htl]; omega)
  have := ((NestSt.Freezes.words64 x.O tms.flatten).mono (chunk64 hrd)).sepConj
    (segs_freeze x b hwr hhi ms tms _ (by rw [hst]; omega)) h ⟨h1, h2, hd, hu, hA, hS⟩
  refine ⟨this.1, ?_⟩
  have h0 : (Chunks (fun R _ => (x.O, tms.flatten) ∈ R) ∗ (SepProp.emp ∗
      CA (fun R R32 => ∀ c (hc : c < ms.length) (hc' : c < tms.length), MsC x b R R32 ms[c] tms[c]))).holds
      (Lend.roImage h) := by
    rw [emp_sepConj]; exact this.2
  have J := entails_trans (sepConj_mono CA.of_chunks (sepConj_mono (entails_trans chunk0 CA.of_chunks)
    (entails_refl _))) (entails_trans (sepConj_mono_right CA.join) CA.join) _ h0
  refine CA.mono ?_ _ J
  rintro R R32 ⟨hAr, hZ, hΨ⟩ hG hU c hc
  have hc' : c < tms.length := by omega
  obtain ⟨hok, hpf, hnf, hpv, hnv, hK⟩ := hΨ c hc hc'
  obtain ⟨hds, cw, hcw, hcs, hlps, hlpe⟩ := hK hG hU
  have h8c : tms[c].length = 8 := h8 _ (List.getElem_mem hc')
  refine ⟨tms[c], cw, [], ?_, hok, hds, ?_, hcw, hcs, hlps, hlpe, ?_, ?_, ?_⟩
  · refine ⟨(x.O, tms.flatten), hAr, 8 * c, ?_, ?_, ?_⟩
    · show x.O + BitVec.ofNat 64 (64 * c) = x.O + BitVec.ofNat 64 (8 * (8 * c))
      rw [show 8 * (8 * c) = 64 * c by omega]
    · rw [h8c, hfl]; omega
    · show tms[c] = (tms.flatten.drop (8 * c)).take tms[c].length
      rw [h8c, hsl c hc']
  · rw [hpf, hpv]; exact hU
  · rw [hnf]; exact ⟨((0#64 : BitVec 64), ([] : List (BitVec 64))), hZ, 0, by simp, by simp, by simp⟩
  · rw [hnv]; rfl
  · intro i hi
    exact absurd hi (by rw [hnv]; simp)

end MsFreeze

end ConLecheX86.Prove.F11.Drv.PassFreeze
