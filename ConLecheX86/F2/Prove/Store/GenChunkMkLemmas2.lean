import ConLecheX86.Prove.Store.GenMk
import ConLecheX86.F2.Prove.Store.GenVar2
import ConLecheX86.Prove.Store.GenVarLemmas
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.BehindKeep

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.GenChunkMk
open_if_ns ConLecheX86.Prove.Store.GenChunkMk ConLecheX86.Prove.Store ConLecheX86.Prove

set_option linter.unusedSectionVars false

variable [XHost]

/-! ## Comparisons and word indices -/

omit [XHost] in
theorem ult_false {a b : BitVec 64} (h : a.ult b = false) : b.toNat ≤ a.toNat := by
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h; exact h

omit [XHost] in
theorem ult_true {a b : BitVec 64} (h : a.ult b = true) : a.toNat < b.toNat := by
  simp only [BitVec.ult, decide_eq_true_eq] at h; exact h

omit [XHost] in
/-- The last limb's index `-8(%rdi,%rsi,8)`. -/
theorem idx_last {r : BitVec 64} (h1 : 1 ≤ r.toNat) (h2 : r.toNat < 2 ^ 32) :
    (r * 8#64 - 8#64).toNat / 8 = r.toNat - 1 := by
  rw [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem ofNat_toNat_eq {r : BitVec 64} {n : Nat} (h : r.toNat = n) : r = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat]; have := r.isLt; omega

/-! ## Limb lists -/

omit [XHost] in
/-- `limbVal`'s equations, stated here by `rfl` (no equation lemmas of another module are generated). -/
theorem limbVal_nil' : limbVal [] = 0 := rfl

omit [XHost] in
theorem limbVal_cons' (w : BitVec 64) (ws : List (BitVec 64)) :
    limbVal (w :: ws) = w.toNat + 2 ^ 64 * limbVal ws := rfl

omit [XHost] in
theorem limbList_succ' (k v : Nat) : limbList (k + 1) v = BitVec.ofNat 64 v :: limbList k (v / 2 ^ 64) := rfl

omit [XHost] in
theorem limbs_def' (v : Nat) : limbs v = if v = 0 then 0 else Nat.log2 v / 64 + 1 := rfl

omit [XHost] in
theorem limbVal_lt : ∀ ls : List (BitVec 64), limbVal ls < 2 ^ (64 * ls.length)
  | [] => by rw [limbVal_nil']; exact Nat.one_le_two_pow
  | w :: ws => by
    have h1 := limbVal_lt ws
    have h2 := w.isLt
    have e : 2 ^ (64 * (w :: ws).length) = 2 ^ 64 * 2 ^ (64 * ws.length) := by
      rw [← Nat.pow_add]; congr 1; simp only [List.length_cons]; omega
    rw [e]
    have h3 : 2 ^ 64 * (limbVal ws + 1) ≤ 2 ^ 64 * 2 ^ (64 * ws.length) := Nat.mul_le_mul_left _ h1
    rw [limbVal_cons']
    rw [Nat.mul_add, Nat.mul_one] at h3
    omega

omit [XHost] in
theorem limbVal_ge : ∀ ls : List (BitVec 64), ls ≠ [] → ls.getD (ls.length - 1) 0#64 ≠ 0#64 →
    2 ^ (64 * (ls.length - 1)) ≤ limbVal ls
  | [], h, _ => absurd rfl h
  | [w], _, hw => by
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self, List.getD_cons_zero] at hw
    have : w.toNat ≠ 0 := fun h0 => hw (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
    rw [limbVal_cons', limbVal_nil']
    simp only [List.length_cons, List.length_nil]
    omega
  | w :: w' :: r, _, hw => by
    have hw' : (w' :: r).getD ((w' :: r).length - 1) 0#64 ≠ 0#64 := by
      simp only [List.length_cons] at hw ⊢
      rw [show r.length + 1 + 1 - 1 = r.length + 1 by omega, List.getD_cons_succ] at hw
      rw [show r.length + 1 - 1 = r.length by omega]
      exact hw
    have ih := limbVal_ge (w' :: r) (by simp) hw'
    have e : 2 ^ (64 * ((w :: w' :: r).length - 1)) = 2 ^ 64 * 2 ^ (64 * ((w' :: r).length - 1)) := by
      rw [← Nat.pow_add]; congr 1; simp only [List.length_cons]; omega
    rw [e]
    have h3 : 2 ^ 64 * 2 ^ (64 * ((w' :: r).length - 1)) ≤ 2 ^ 64 * limbVal (w' :: r) :=
      Nat.mul_le_mul_left _ ih
    show _ ≤ w.toNat + 2 ^ 64 * limbVal (w' :: r)
    omega

omit [XHost] in
theorem limbs_limbVal {ls : List (BitVec 64)} (hne : ls ≠ []) (hl : ls.getD (ls.length - 1) 0#64 ≠ 0#64) :
    limbs (limbVal ls) = ls.length := by
  have h1 := limbVal_lt ls
  have h2 := limbVal_ge ls hne hl
  have hp := List.length_pos_iff.mpr hne
  have hv0 : limbVal ls ≠ 0 := by
    have := Nat.one_le_two_pow (n := 64 * (ls.length - 1)); omega
  rw [limbs_def', ite_eq_right_iff.mpr (fun h => absurd h hv0)]
  have a := (Nat.le_log2 hv0).mpr h2
  have b := (Nat.log2_lt hv0).mpr h1
  omega

omit [XHost] in
theorem limbList_limbVal : ∀ ls : List (BitVec 64), limbList ls.length (limbVal ls) = ls
  | [] => rfl
  | w :: ws => by
    rw [List.length_cons, limbList_succ', limbVal_cons']
    have hw := w.isLt
    have e1 : BitVec.ofNat 64 (w.toNat + 2 ^ 64 * limbVal ws) = w := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw]
    have e2 : (w.toNat + 2 ^ 64 * limbVal ws) / 2 ^ 64 = limbVal ws := by
      rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hw, Nat.zero_add]
    rw [e1, e2, limbList_limbVal ws]

omit [XHost] in
theorem big_limbVal {ls : List (BitVec 64)} (h2 : 2 ≤ ls.length) (hl : ls.getD (ls.length - 1) 0#64 ≠ 0#64) :
    2 ^ 64 ≤ limbVal ls := by
  have hne : ls ≠ [] := fun e => by rw [e] at h2; simp at h2
  have := limbVal_ge ls hne hl
  have h3 : 2 ^ 64 ≤ 2 ^ (64 * (ls.length - 1)) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

omit [XHost] in
theorem bn_words {n : Nat} (h : 2 ^ 64 ≤ n) : (Node.e (.natLit n)).words = 5 + limbs n := by
  show (if n < 2 ^ 64 then 3 else 5 + limbs n) = 5 + limbs n
  split <;> omega

omit [XHost] in
theorem bn_keyWords {ls : List (BitVec 64)} (hne : ls ≠ []) (hl : ls.getD (ls.length - 1) 0#64 ≠ 0#64) :
    genKeyWords (.e (.natLit (limbVal ls))) = BitVec.ofNat 64 ls.length :: ls := by
  show BitVec.ofNat 64 (limbs (limbVal ls)) :: limbList (limbs (limbVal ls)) (limbVal ls) = _
  rw [limbs_limbVal hne hl, limbList_limbVal]

omit [XHost] in
theorem bn_words' {n : Nat} (h : 2 ^ 64 ≤ n) : (Node.e (.natLit n)).words = 5 + limbs n := bn_words h

omit [XHost] in
/-- The mask `-2` clears bit 0. -/
theorem and_m2_toNat (y : BitVec 64) : (y &&& 18446744073709551614#64).toNat = 2 * (y.toNat / 2) := by
  rw [BitVec.toNat_and]
  have hm : (18446744073709551614#64).toNat = (2 ^ 63 - 1) <<< 1 := by decide
  rw [hm, ConLecheX86.Prove.Store.and_mask]
  have := y.isLt
  omega

omit [XHost] in
/-- **The code's placement is `placeU`** (`st_mk_bignat.s:56-58`): `(top + 1) & -2 = top + top % 2`, the placement
of a node that is not 12 bytes. -/
theorem place_code {top : Nat} (h : top < 2 ^ 63) :
    (BitVec.ofNat 64 top + 1#64 &&& 18446744073709551614#64) = BitVec.ofNat 64 (top + top % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [and_m2_toNat, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- **The room test** (`leaq (%r8,%rdx,2), %r9; cmpq 80(%r14), %r9; ja`, `rdx = k + 5`): the placement plus the
chunk's units fits below the limit. -/
theorem room2 {lim top : Nat} {r : BitVec 64}
    (h : (BitVec.ofNat 64 lim).ult ((BitVec.ofNat 64 top + 1#64 &&& 18446744073709551614#64) + (r + 5#64) * 2#64) =
      false)
    (hr : r.toNat < 2 ^ 32) (ht : top ≤ lim) (hl : lim ≤ 2 ^ 32) : top + top % 2 + 2 * (r.toNat + 5) ≤ lim := by
  rw [place_code (by omega)] at h
  have h := ult_false h
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat] at h
  omega

omit [XHost] in
/-- A big literal is not a 12-byte node: its placement is `top + top % 2`. -/
theorem placeU_natLit (top n : Nat) : placeU top (.e (.natLit n)) = top + top % 2 := rfl

omit [XHost] in
theorem units_natLit_big {n : Nat} (h : 2 ^ 64 ≤ n) : (Node.e (.natLit n)).units = 2 * (5 + limbs n) := by
  show (if (Node.e (.natLit n)).small then 3 else 2 * (Node.e (.natLit n)).words) = _
  rw [show (Node.e (.natLit n)).small = false from rfl, bn_words' h]; rfl

/-! ## Facts of the second form for T_GEN's nodes -/

omit [XHost] in
theorem gen_span2 {st : Store} (hwf : st.WF2) {g : Handle} {w : Node} (hw : st.node? g = some w) :
    2 ≤ (g : Nat) ∧ (g : Nat) + w.units ≤ st.top := by
  unfold Store.node? at hw
  obtain ⟨ent, hent, rfl⟩ := Option.map_eq_some_iff.mp hw
  exact hwf.span g ent hent

omit [XHost] in
theorem small_of_genFixed {v : Node} (h : genFixed v = true) : v.small = false := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|_|_|_|_) <;> simp_all [genFixed, Node.small]

omit [XHost] in
theorem small_of_genVar {v : Node} (h : genVar v = true) : v.small = false := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|_|_|_|_) <;> simp_all [genVar, Node.small]

omit [XHost] in
theorem units_of_big {v : Node} (h : v.small = false) : v.units = 2 * v.words := by
  unfold Node.units; rw [h]; rfl

/-! ## Images that agree with the old image below the top -/

omit [XHost] in
/-- T_GEN's facts read the store's nodes only. -/
theorem GenOKx.padTop2 {st : Store} {g : GenImg} (hg : GenOKx st g) (v : Node) : GenOKx (st.padTop2 v) g :=
  ⟨hg.lg_pos, hg.lg_le31, hg.len, hg.count, hg.limit, hg.limit_lt, hg.sound, hg.complete, hg.lg_ge3, hg.al8,
    hg.nowrap, hg.flg_ge3, hg.flg_le⟩

omit [XHost] in
/-- The payload units' facts read the store's nodes only. -/
theorem PayloadOK2.padTop2 {st : Store} {us : List (BitVec 32)} (hp : PayloadOK2 st us) (v : Node) :
    PayloadOK2 (st.padTop2 v) us :=
  ⟨hp.fixW2, hp.key2, hp.bigLink2, hp.natBit2⟩

omit [XHost] in
/-- The payload units of the second form are read inside the nodes: an image that agrees below the top keeps them. -/
theorem PayloadOK2.of_agree {st : Store} {us us' : List (BitVec 32)} (hwf : st.WF2) (hp : PayloadOK2 st us)
    (hag : ∀ j, j < st.top → us'.getD j 0 = us.getD j 0) : PayloadOK2 st us' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h v hv hf
    obtain ⟨h1, h3⟩ := hp.fixW2 h v hv hf
    have hs := gen_span2 hwf hv
    have h2 := gen_two_le_words v
    have hu := units_of_big (small_of_genFixed hf)
    refine ⟨by rw [u64At_congr (fun m hm => hag m (by simp only [Handle] at *; omega))]; exact h1, fun hk => ?_⟩
    have h4 := gen_key3_words hk
    rw [u64At_congr (fun m hm => hag m (by simp only [Handle] at *; omega))]; exact h3 hk
  · intro h v hv hvar j hj
    have hs := gen_span2 hwf hv
    have hc := gen_chunk_span hvar
    have hu := units_of_big (small_of_genVar hvar)
    rw [u64At_congr (fun m hm => hag m (by simp only [Handle] at *; omega))]; exact hp.key2 h v hv hvar j hj
  · intro h n hv hbig
    obtain ⟨h1, h3⟩ := hp.bigLink2 h n hv hbig
    have hs := gen_span2 hwf hv
    rw [units_natLit_big hbig] at hs
    rw [u64At_congr (fun m hm => hag m (by simp only [Handle] at *; omega)),
      u64At_congr (fun m hm => hag m (by simp only [Handle] at *; omega))]
    exact ⟨h1, h3⟩
  · intro h v hv
    have hs := gen_span2 hwf hv
    have hu := Node.units_pos v
    have e : hdrAt us' h = hdrAt us h := by
      unfold hdrAt; rw [hag h (by simp only [Handle] at *; omega)]
    rw [e]; exact hp.natBit2 h v hv

theorem StoreImgOK2.pad {st : Store} {img : StoreImg2} (v : Node) (hok : StoreImgOK2 st img)
    (L : List (BitVec 32)) (hlen : L.length = img.us.length) (hag : ∀ j, j < img.top → L.getD j 0 = img.us.getD j 0)
    (hc : placeU st.top v ≤ st.cap)
    (hpad : img.top < placeU img.top v → L.getD img.top 0 = 0 ∧ img.top + 3 ≤ img.us.length) :
    StoreImgOK2 (st.padTop2 v) { img with us := L, top := placeU img.top v } := by
  have htop := hok.top
  have h2 := hok.wf2.top_two
  refine ⟨hok.wf2.padTop2 v hc, ⟨?_, ?_, ?_, ?_, fun h ent hent =>
    ArenaOK2.fvr_old (st := st) hok.wf hok.arena (fun m hm => hag m (by rw [htop]; exact hm)) hent⟩,
    ?_, hok.limit, hok.tapp.congr (fun _ => rfl),
    hok.tlam.congr (fun _ => rfl), hok.tpi.congr (fun _ => rfl),
    BehindOK.raise hok.wf2 hok.behind (fun _ => rfl) (Nat.le_of_eq hlen.symm) (fun j hj => hag j (by rw [htop]; exact hj)) (fun hp => ?_),
    Nat.le_trans hok.floor (top_le_place _ _), hok.tie_same (fun _ => rfl)⟩
  · show L.length = st.cap
    rw [hlen]; exact hok.arena.len
  · show L.getD 0 0 = 0
    rw [hag 0 (by omega)]; exact hok.arena.unit0
  · show L.getD 1 0 = 0
    rw [hag 1 (by omega)]; exact hok.arena.unit1
  · intro h ent hent
    obtain ⟨hh, hf⟩ := hok.arena.node h ent hent
    have hs := hok.wf2.span h ent hent
    have hu := Node.units_pos ent.node
    refine ⟨?_, fieldsOK2_of_eq (fun m hm => hag m (by simp only [Handle] at *; omega)) hf⟩
    have e : hdrAt L h = hdrAt img.us h := by
      unfold hdrAt; rw [hag h (by simp only [Handle] at *; omega)]
    rw [e]; exact hh
  · show placeU img.top v = placeU st.top v
    rw [htop]
  · obtain ⟨h1, h3⟩ := hpad (by rw [htop]; exact hp)
    rw [← htop]
    refine ⟨h1, by show img.top + 3 ≤ L.length; rw [hlen]; exact h3, fun _ hl => ?_⟩
    exact absurd (place_le_succ st.top v) (Nat.not_le.mpr (by rw [htop] at hl; exact hl))

theorem grow2_of_cand {img img' : StoreImg2} {L : List (BitVec 32)} {p : Nat} (hlen : L.length = img.us.length)
    (hag : ∀ j, j < img.top → L.getD j 0 = img.us.getD j 0) (htp : img.top ≤ p)
    (h : Grow2 { img with us := L, top := p } img') : Grow2 img img' :=
  ⟨h.len.trans hlen, fun j hj => (h.old j (by show j < p; omega)).trans (hag j hj),
    Nat.le_trans htp h.top, h.tabs, h.keep⟩

/-- **`st_gen_var`'s post at the candidate image is the maker's post at the old image**, with the pad: the candidate
image is the old units with the pad and the candidate written at and above the old top, its top word at the
placement `p`; the returned handle is an old node or at or above `p`. -/
theorem genMadePost2_cand {m : Option (Handle × Store)} {img : StoreImg2} {L : List (BitVec 32)} {g : GenImg}
    {fw : List Nat} {p p' : Nat} {t s u : MachineData} (hlen : L.length = img.us.length)
    (hag : ∀ j, j < img.top → L.getD j 0 = img.us.getD j 0) (htp : img.top ≤ p)
    (hpad : img.top < p → L.getD img.top 0 = 0)
    (hh : ∀ (h : Handle) (st' : Store), m = some (h, st') → h < img.top ∨ p ≤ h)
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) :
    GenMadePost2 m { img with us := L, top := p } g fw p' s u ⊢ GenMadePost2 m img g fw p t u := by
  delta GenMadePost2
  rw [h14, h15]
  refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun g' => ?_
  refine entails_trans ?_ (sepExists_intro st')
  refine entails_trans ?_ (sepExists_intro img')
  refine entails_trans ?_ (sepExists_intro g')
  refine pure_elim fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩ => ?_
  refine pure_intro ⟨h1, h2, h3, h4, grow2_of_cand hlen hag htp h5, h6, h7, fun w hw hle => ?_, fun hlt => ?_⟩
  · rcases hh _ _ h1 with hlt | hge
    · exact absurd hle (Nat.not_le.mpr hlt)
    · exact h8 w hw hge
  · have e := h5.old img.top (by show img.top < p; exact hlt)
    rw [e]; exact hpad hlt
/-! ## The jump to `st_gen_var` (the `genVarC` forms of `GenMk.tail` and `GenMk.fix_jump`) -/

theorem tailV {A : Type} {C : Contract A} {x : A} {xf : GenFix.Args} {F R : SepProp} {ra : Int64}
    {t s : MachineData} {st : MachineState}
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hkept : Kept t s)
    (hpost : ∀ u, GenVar.genVarC.post xf s.noMem u ∗ F ⊢ C.post x t.noMem u)
    (hres : ∀ u, C.res x t.noMem u)
    (hends : ∀ a u, MakerEnds t.noMem a u → C.ends x t.noMem a u)
    (h : GenVar.genVarC.Outcome 0 xf (F ∗ R) ra s st) : C.Outcome 0 x R ra t st := by
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rcases h with ⟨hpc, ⟨hrsp, hdf, hsv, hm⟩, hk, -⟩ | ⟨he, hm⟩
  · refine Or.inl ⟨hpc, ⟨?_, hdf, ?_, ?_⟩, ?_, hres _⟩
    · rw [hrsp, hsp]
    · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hsv
      exact ⟨b1.trans hbx, b2.trans hbp, b3.trans h12, b4.trans h13, b5.trans h14, b6.trans h15⟩
    · rw [hsp] at hm
      refine Std.ExtHashMap.sep_mono (fun _ h => h)
        (fun m0 hm0 => Std.ExtHashMap.sep_mono (fun _ h => h) (fun m hm' => ?_) hm0) hm
      rw [← sepConj_assoc] at hm'
      exact Satisfies.mono (sepConj_mono_left (hpost _)) hm'
    · obtain ⟨k1, k2, k3, k4⟩ := hk
      obtain ⟨j1, j2, j3, j4⟩ := hkept
      exact ⟨k1.trans j1, k2.trans j2, k3.trans j3, k4.trans j4⟩
  · refine Or.inr ⟨hends _ _ (GenMk.makerEnds_entry hsp h14 h15 hkept he), ?_⟩
    rw [← sepConj_assoc] at hm
    exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

theorem var_jump {A : Type} {C : Contract A} {x : A} {xf : GenFix.Args} {F R : SepProp} {ra : Int64}
    {t s : MachineData}
    (hgv : GenVar.genVarC.Meets 0 (Kraken.Labels.label! "st_gen_var"))
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hdf : s.df = false)
    (hkept : Kept t s) (hal : s.regs.rsp.toBitVec.toNat % 16 = 8)
    (hm : s.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (GenVar.genVarC.pre xf s.noMem ∗ (F ∗ R)))
    (hargs : GenVar.genVarC.args xf s.noMem) (hacc : GenVar.genVarC.acc xf s.noMem) (hstk : StackOK 0 s)
    (hpost : ∀ u, GenVar.genVarC.post xf s.noMem u ∗ F ⊢ C.post x t.noMem u)
    (hres : ∀ u, C.res x t.noMem u)
    (hends : ∀ a u, MakerEnds t.noMem a u → C.ends x t.noMem a u)
    {Q : MachineState → Prop} (hQ : ∀ st, C.Outcome 0 x R ra t st → Q st) :
    Runs (Kraken.Labels.label! "st_gen_var") s Q :=
  Contract.Meets.use hgv (GenMk.call0_of_sat hal hdf hm) hargs hacc hstk
    (fun _ hst => Eventually.done _ (hQ _ (tailV hsp hsaved hkept hpost hres hends hst)))

/-! ## The big literal's candidate, in units -/

/-- A 64-bit store of `v` at unit `j` (the form `WordsAt2`'s store lemmas leave). -/
def set64 (us : List (BitVec 32)) (j : Nat) (v : BitVec 64) : List (BitVec 32) :=
  (us.set j (v.extractLsb' 0 32)).set (j + 1) (v.extractLsb' 32 32)

/-- The pad and the candidate's first five words: unit `c0` (the old top) 0, then at units `c`, `c + 2`, `c + 4`,
`c + 6`, `c + 8` the header, the link `c + 6` (the NAT part's unit handle), the cache word 0, `T_NAT`, the limb
count. -/
def bnBase (us : List (BitVec 32)) (c0 c : Nat) (hd : BitVec 64) (k : Nat) : List (BitVec 32) :=
  set64 (set64 (set64 (set64 (set64 (us.set c0 0#32) c hd) (c + 2) (BitVec.ofNat 64 (c + 6))) (c + 4) 0#64)
    (c + 6) 29#64) (c + 8) (BitVec.ofNat 64 k)

def bnUs (us : List (BitVec 32)) (c0 c : Nat) (hd : BitVec 64) (ls : List (BitVec 64)) : Nat → List (BitVec 32)
  | 0 => bnBase us c0 c hd ls.length
  | i + 1 => set64 (bnUs us c0 c hd ls i) (c + 10 + 2 * i) (ls.getD i 0#64)

/-! The halves of the candidate's constant words, in the form the stepper leaves them. -/
omit [XHost] in theorem lo_6153 : BitVec.extractLsb' 0 32 (6153#64) = 6153#32 := by decide
omit [XHost] in theorem hi_6153 : BitVec.extractLsb' 32 32 (6153#64) = 0#32 := by decide
omit [XHost] in theorem lo_7177 : BitVec.extractLsb' 0 32 (7177#64) = 7177#32 := by decide
omit [XHost] in theorem hi_7177 : BitVec.extractLsb' 32 32 (7177#64) = 0#32 := by decide
omit [XHost] in theorem lo_0 : BitVec.extractLsb' 0 32 (0#64) = 0#32 := by decide
omit [XHost] in theorem hi_0 : BitVec.extractLsb' 32 32 (0#64) = 0#32 := by decide
omit [XHost] in theorem lo_29 : BitVec.extractLsb' 0 32 (29#64) = 29#32 := by decide
omit [XHost] in theorem hi_29 : BitVec.extractLsb' 32 32 (29#64) = 0#32 := by decide

omit [XHost] in
theorem bnUs_zero (us : List (BitVec 32)) (c0 c : Nat) (hd : BitVec 64) (ls : List (BitVec 64)) :
    bnUs us c0 c hd ls 0 = bnBase us c0 c hd ls.length := rfl

omit [XHost] in
theorem bnUs_succ (us : List (BitVec 32)) (c0 c : Nat) (hd : BitVec 64) (ls : List (BitVec 64)) (i : Nat) :
    bnUs us c0 c hd ls (i + 1) = set64 (bnUs us c0 c hd ls i) (c + 10 + 2 * i) (ls.getD i 0#64) := rfl

omit [XHost] in
/-- `bnUs` one step on, in the raw form of a 64-bit store (two unit stores). -/
theorem bnUs_succ' (us : List (BitVec 32)) (c0 c : Nat) (hd : BitVec 64) (ls : List (BitVec 64)) (i : Nat) :
    bnUs us c0 c hd ls (i + 1) = ((bnUs us c0 c hd ls i).set (c + 10 + 2 * i) ((ls.getD i 0#64).extractLsb' 0 32)).set
      (c + 10 + 2 * i + 1) ((ls.getD i 0#64).extractLsb' 32 32) := rfl

omit [XHost] in
theorem set64_length (us : List (BitVec 32)) (j : Nat) (v : BitVec 64) : (set64 us j v).length = us.length := by
  simp [set64]

omit [XHost] in
theorem bnUs_length (us : List (BitVec 32)) (c0 c : Nat) (hd : BitVec 64) (ls : List (BitVec 64)) :
    ∀ i, (bnUs us c0 c hd ls i).length = us.length
  | 0 => by simp [bnUs, bnBase, set64_length]
  | i + 1 => by rw [bnUs_succ, set64_length, bnUs_length us c0 c hd ls i]

omit [XHost] in
theorem getD_set64_ne (us : List (BitVec 32)) {j k : Nat} (v : BitVec 64) (h0 : k ≠ j) (h1 : k ≠ j + 1) :
    (set64 us j v).getD k 0 = us.getD k 0 := by
  unfold set64
  exact getD_pair_neU us j k _ _ h0 h1

omit [XHost] in
theorem u64At_set64_self (us : List (BitVec 32)) (j : Nat) (v : BitVec 64) (hj : j + 1 < us.length) :
    u64At (set64 us j v) j = v :=
  u64At_set_halvesU us j v hj

omit [XHost] in
theorem u64At_set64_ne (us : List (BitVec 32)) {j k : Nat} (v : BitVec 64) (h : k + 1 < j ∨ j + 1 < k) :
    u64At (set64 us j v) k = u64At us k := by
  unfold u64At
  rw [getD_set64_ne us v (by omega) (by omega), getD_set64_ne us v (by omega) (by omega)]

omit [XHost] in
/-- Below the pad, the candidate's units are the old ones. -/
theorem bnUs_old (us : List (BitVec 32)) {c0 c : Nat} (hd : BitVec 64) (ls : List (BitVec 64)) (hc : c0 ≤ c) :
    ∀ i j, j < c0 → (bnUs us c0 c hd ls i).getD j 0 = us.getD j 0
  | 0, j, hj => by
    rw [bnUs_zero]; unfold bnBase
    rw [getD_set64_ne _ _ (by omega) (by omega), getD_set64_ne _ _ (by omega) (by omega),
      getD_set64_ne _ _ (by omega) (by omega), getD_set64_ne _ _ (by omega) (by omega),
      getD_set64_ne _ _ (by omega) (by omega)]
    exact getD_set_ne2 (by omega)
  | i + 1, j, hj => by
    rw [bnUs_succ, getD_set64_ne _ _ (by omega) (by omega)]
    exact bnUs_old us hd ls hc i j hj

omit [XHost] in
/-- The pad unit: 0 when the candidate is placed above it. -/
theorem bnUs_pad (us : List (BitVec 32)) {c0 c : Nat} (hd : BitVec 64) (ls : List (BitVec 64)) (hc : c0 < c)
    (hl : c0 < us.length) : ∀ i, (bnUs us c0 c hd ls i).getD c0 0 = 0
  | 0 => by
    rw [bnUs_zero]; unfold bnBase
    rw [getD_set64_ne _ _ (by omega) (by omega), getD_set64_ne _ _ (by omega) (by omega),
      getD_set64_ne _ _ (by omega) (by omega), getD_set64_ne _ _ (by omega) (by omega),
      getD_set64_ne _ _ (by omega) (by omega)]
    exact getD_set_self2 hl
  | i + 1 => by
    rw [bnUs_succ, getD_set64_ne _ _ (by omega) (by omega)]
    exact bnUs_pad us hd ls hc hl i

omit [XHost] in
/-- The first five words of the candidate (the limbs are written above them). -/
theorem bnUs_base (us : List (BitVec 32)) (c0 c : Nat) (hd : BitVec 64) (ls : List (BitVec 64))
    (hlen : c + 10 ≤ us.length) (i : Nat) :
    u64At (bnUs us c0 c hd ls i) c = hd ∧ u64At (bnUs us c0 c hd ls i) (c + 2) = BitVec.ofNat 64 (c + 6) ∧
    u64At (bnUs us c0 c hd ls i) (c + 4) = 0#64 ∧ u64At (bnUs us c0 c hd ls i) (c + 6) = 29#64 ∧
    u64At (bnUs us c0 c hd ls i) (c + 8) = BitVec.ofNat 64 ls.length := by
  induction i with
  | zero =>
    rw [bnUs_zero]; unfold bnBase
    have L := fun (l : List (BitVec 32)) (j : Nat) (v : BitVec 64) => set64_length l j v
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [u64At_set64_ne _ _ (by omega), u64At_set64_ne _ _ (by omega), u64At_set64_ne _ _ (by omega),
        u64At_set64_ne _ _ (by omega), u64At_set64_self _ _ _ (by simp only [List.length_set]; omega)]
    · rw [u64At_set64_ne _ _ (by omega), u64At_set64_ne _ _ (by omega), u64At_set64_ne _ _ (by omega),
        u64At_set64_self _ _ _ (by simp only [L, List.length_set]; omega)]
    · rw [u64At_set64_ne _ _ (by omega), u64At_set64_ne _ _ (by omega),
        u64At_set64_self _ _ _ (by simp only [L, List.length_set]; omega)]
    · rw [u64At_set64_ne _ _ (by omega), u64At_set64_self _ _ _ (by simp only [L, List.length_set]; omega)]
    · rw [u64At_set64_self _ _ _ (by simp only [L, List.length_set]; omega)]
  | succ i ih =>
    rw [bnUs_succ]
    obtain ⟨a, b, c', d, e⟩ := ih
    exact ⟨by rw [u64At_set64_ne _ _ (by omega)]; exact a, by rw [u64At_set64_ne _ _ (by omega)]; exact b,
      by rw [u64At_set64_ne _ _ (by omega)]; exact c', by rw [u64At_set64_ne _ _ (by omega)]; exact d,
      by rw [u64At_set64_ne _ _ (by omega)]; exact e⟩

omit [XHost] in
theorem bnUs_limb (us : List (BitVec 32)) (c0 c : Nat) (hd : BitVec 64) (ls : List (BitVec 64))
    (hlen : c + 10 + 2 * ls.length ≤ us.length) :
    ∀ i j, j < i → i ≤ ls.length → u64At (bnUs us c0 c hd ls i) (c + 10 + 2 * j) = ls.getD j 0#64
  | 0, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | i + 1, j, hj, hi => by
    rw [bnUs_succ]
    by_cases e : j = i
    · subst e; exact u64At_set64_self _ _ _ (by rw [bnUs_length]; omega)
    · rw [u64At_set64_ne _ _ (by omega)]; exact bnUs_limb us c0 c hd ls hlen i j (by omega) (by omega)

/-- The header words of the big literal (`6153` = tag 9 | F_BIGNAT | height class 1; `| 1024` = F_NRES when
the `Nat` trio is not in the prefix chain). -/
def BnHdr (st : Store) (hd : BitVec 64) : Prop :=
  (hd = 6153#64 ∧ st.natRes = true) ∨ (hd = 7177#64 ∧ st.natRes = false)

omit [XHost] in
theorem bnHdr_ok {st : Store} {hd : BitVec 64} (h : BnHdr st hd) (n : Nat) (hn : 2 ^ 64 ≤ n) :
    hd.toNat < 2 ^ 32 ∧ HdrOK hd (.e (.natLit n)) (hdrOf st (.e (.natLit n))) (st.resOf (.e (.natLit n))) ∧
      NatBitOK hd (.e (.natLit n)) ∧ fld hd 12 4 = 1 := by
  have hhd : hdrOf st (.e (.natLit n)) = {} := rfl
  have hres : st.resOf (.e (.natLit n)) = st.natRes := rfl
  rw [hhd, hres]
  rcases h with ⟨rfl, hr⟩ | ⟨rfl, hr⟩ <;> rw [hr] <;>
    refine ⟨by decide, ⟨by rw [show tagOf (Node.e (NodeE.natLit n)) = 9 from rfl]; decide, propext (by decide), propext (by decide), propext (by decide), by decide⟩,
      ?_, by decide⟩ <;>
    exact propext ⟨fun _ => hn, fun _ => by decide⟩

omit [XHost] in
/-- A header word below `2 ^ 32` at unit `c` is the header unit zero-extended. -/
theorem hdrAt_of_u64At {us : List (BitVec 32)} {c : Nat} {hd : BitVec 64} (h : u64At us c = hd)
    (hl : hd.toNat < 2 ^ 32) : hdrAt us c = hd := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_hdrAtU, ← u64At_low, h]
  omega

omit [XHost] in
theorem cand_bn {st : Store} {us : List (BitVec 32)} {c0 c : Nat} {hd : BitVec 64} {ls : List (BitVec 64)}
    (hlen : c + 10 + 2 * ls.length ≤ us.length) (hk2 : 2 ≤ ls.length) (hl : ls.getD (ls.length - 1) 0#64 ≠ 0#64)
    (hhd : BnHdr st hd) :
    GenVar.CandOK st (bnUs us c0 c hd ls ls.length) c (.e (.natLit (limbVal ls))) := by
  have hne : ls ≠ [] := fun e => by rw [e] at hk2; simp at hk2
  have hbig := big_limbVal hk2 hl
  obtain ⟨b0, b1, b2, b3, b4⟩ := bnUs_base us c0 c hd ls (by omega) ls.length
  obtain ⟨hlt, hok, hnb, hcl⟩ := bnHdr_ok hhd _ hbig
  have hh := hdrAt_of_u64At b0 hlt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [b0]; exact hlt
  · rw [hh]; exact hok
  · rw [hh]; exact hnb
  · intro n _; rw [hh]; exact hcl
  · intro n _
    exact ⟨b1, b2, b3⟩
  · intro j hj
    rw [bn_keyWords hne hl] at hj ⊢
    have e3 : genOff (.e (.natLit (limbVal ls))) = 3 := rfl
    rw [e3]
    rcases j with _ | j
    · rw [show c + 2 * (3 + 1 + 0) = c + 8 by omega, b4, List.getD_cons_zero]
    · simp only [List.length_cons] at hj
      rw [show c + 2 * (3 + 1 + (j + 1)) = c + 10 + 2 * j by omega, List.getD_cons_succ,
        bnUs_limb us c0 c hd ls hlen ls.length j (by omega) (Nat.le_refl _)]

end ConLecheX86.F2.Prove.Store.GenChunkMk
