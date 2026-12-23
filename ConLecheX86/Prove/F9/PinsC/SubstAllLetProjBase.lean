import ConLecheX86.Prove.F9.PinsC.SubstAllLemmas

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.Walk (MemoOK StampsLe slotOf kslot wKey wGen wRes aWords kSlots)

namespace ConLecheX86.Prove.F9.PinsC.SCA

open ConLecheX86.Prove.F9.PinsC

/-! ## Reading the arena -/

theorem lp_idx24 {r : BitVec 64} {e : Nat} (hr : r.toNat = e) (he : e < 2 ^ 32) :
    (r * 8#64 + 24#64).toNat / 8 = e + 3 := by
  rw [BitVec.toNat_add, BitVec.toNat_mul, hr]; simp only [BitVec.toNat_ofNat]; omega

/-- A `letE` node's children: below it, and expressions. -/
theorem lp_let_facts {st : Store} (hwf : st.WF) {e ty v b : Nat} (hv : st.viewE? e = some (.letE ty v b)) :
    ty < e ∧ v < e ∧ b < e ∧ (st.decodeE ty).isSome ∧ (st.decodeE v).isSome ∧ (st.decodeE b).isSome := by
  have hd := decodeE_isSome_of_view hwf hv
  rw [Store.decodeE.eq_def, hv] at hd
  simp only at hd
  by_cases h1 : ty < e
  · by_cases h2 : v < e
    · by_cases h3 : b < e
      · rw [dif_pos h1, dif_pos h2, dif_pos h3, opt3_isSome] at hd
        simp only [Bool.and_eq_true] at hd
        exact ⟨h1, h2, h3, hd.1.1, hd.1.2, hd.2⟩
      · rw [dif_pos h1, dif_pos h2, dif_neg h3] at hd; simp at hd
    · rw [dif_pos h1, dif_neg h2] at hd; simp at hd
  · rw [dif_neg h1] at hd; simp at hd

/-- A `proj` node's children: the structure name (a name below it) and the expression (below it). -/
theorem lp_proj_facts {st : Store} (hwf : st.WF) {e sn i y : Nat} (hv : st.viewE? e = some (.proj sn i y)) :
    y < e ∧ sn < e ∧ (st.decodeN sn).isSome ∧ (st.decodeE y).isSome := by
  have hd := decodeE_isSome_of_view hwf hv
  rw [Store.decodeE.eq_def, hv] at hd
  simp only at hd
  by_cases h1 : y < e
  · rw [dif_pos h1, opt2_isSome, below_isSome] at hd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
    exact ⟨h1, hd.1.1, hd.1.2, hd.2⟩
  · rw [dif_neg h1] at hd; simp at hd

/-! ## The walk -/

theorem lp_scaM_dec {n r : Nat} {st st' : Store} {e e' : Nat} (hwf : st.WF) (hn : (st.decodeN n).isSome)
    (hr : (st.decodeE r).isSome) (he : (st.decodeE e).isSome) (h : scaM n r st e = some (e', st')) :
    st'.WF ∧ st.Ext st' ∧ (st'.decodeE e').isSome := by
  obtain ⟨N, hN⟩ := Option.isSome_iff_exists.mp hn
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp hr
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp he
  have h' : scaM' n r st e = some (e', st') := h
  rw [scaM'_eq_F hwf hN hR] at h'
  obtain ⟨g, d⟩ := substAllF_spec hwf hN hR hE h'
  obtain ⟨w', x'⟩ := g.wf_ext hwf
  exact ⟨w', x', by rw [d]; rfl⟩

/-- The walk at a `letE` node, from the walks of its three children. -/
theorem lp_scaM_let {n r : Nat} {st st1 st2 st3 : Store} {e ty v b r1 r2 r3 : Nat} (hwf : st.WF)
    (hn : (st.decodeN n).isSome) (hr : (st.decodeE r).isSome) (hv : st.viewE? e = some (.letE ty v b))
    (h1 : scaM n r st ty = some (r1, st1)) (h2 : scaM n r st1 v = some (r2, st2))
    (h3 : scaM n r st2 b = some (r3, st3)) :
    scaM n r st e = if r1 == ty && r2 == v && r3 == b then some (e, st3) else st3.mkLetE r1 r2 r3 := by
  obtain ⟨N, hN⟩ := Option.isSome_iff_exists.mp hn
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp hr
  have h1' : scaM' n r st ty = some (r1, st1) := h1
  have h2' : scaM' n r st1 v = some (r2, st2) := h2
  have h3' : scaM' n r st2 b = some (r3, st3) := h3
  show scaM' n r st e = _
  rw [scaM_letE hwf hN hR hv, h1']
  dsimp only
  rw [h2']
  dsimp only
  rw [h3']

/-- The walk at a `proj` node, from the walk of its expression. -/
theorem lp_scaM_proj {n r : Nat} {st st1 : Store} {e sn i y r1 : Nat} (hwf : st.WF)
    (hn : (st.decodeN n).isSome) (hr : (st.decodeE r).isSome) (hv : st.viewE? e = some (.proj sn i y))
    (h1 : scaM n r st y = some (r1, st1)) :
    scaM n r st e = if r1 == y then some (e, st1) else st1.mkProj sn i r1 := by
  obtain ⟨N, hN⟩ := Option.isSome_iff_exists.mp hn
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp hr
  have h1' : scaM' n r st y = some (r1, st1) := h1
  show scaM' n r st e = _
  rw [scaM_proj hwf hN hR hv, h1']

/-! ## The memo invariant at a grown store -/

/-- `ScaP` stays when the store grows (`ScaP_ext` with the decode conjunct). -/
theorem lp_ScaP_ext {n r : Nat} {st st' : Store} (hwf : st.WF) (hwf' : st'.WF) (hx : st.Ext st')
    (hn : (st.decodeN n).isSome) (hr : (st.decodeE r).isSome) {k : BitVec 64} {v : BitVec 32}
    (h : ScaP n r st k v) : ScaP n r st' k v := by
  obtain ⟨N, hN⟩ := Option.isSome_iff_exists.mp hn
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp hr
  exact ⟨isSome_decodeE_ext hx h.1, ScaP_ext hwf hwf' hx hN hR h.1 h.2⟩

theorem lp_memo_ext {n r : Nat} {st st' : Store} {gen : BitVec 32} {ws : List (BitVec 64)} (hwf : st.WF)
    (hwf' : st'.WF) (hx : st.Ext st') (hn : (st.decodeN n).isSome) (hr : (st.decodeE r).isSome)
    (hm : MemoOK (ScaP n r st) kSall gen ws) : MemoOK (ScaP n r st') kSall gen ws :=
  hm.mono (fun _ _ h => lp_ScaP_ext hwf hwf' hx hn hr h)

/-! ## Steps of the ghost state -/

variable [XHost]

/-- The access facts after a store step (the other tables' given by the callee's post). -/
theorem lp_qacc {T : Tables} {x x' : QX T} (hs : MakeStep x x') (hacc : T.acc x'.S x'.tv) (h : QAcc x) :
    QAcc x' := by
  obtain ⟨hS, hB, ⟨-, hg, -⟩, -, -, he, hhs, -, -, hwb, -, -⟩ := hs
  obtain ⟨a1, -, a3, a4, a5⟩ := h
  refine ⟨?_, hacc, ?_, ?_, ?_⟩
  · rw [hS, hB]; exact StoreAcc.of_grow a1 hg
  · rw [he]; exact a3
  · rw [hS, hhs]; exact a4
  · rw [hwb]; exact a5

theorem lp_mk_step {T : Tables} {dm : Nat} (hH : Hyps T dm) {x : QX T} {nd : NodeE}
    (hnc : rKids nd = true) {st' : Store} {img' : StoreImg} {tv' : T.Img} {h : Handle}
    (hq : QRep x) (hi : x.st.internE nd = some (h, st')) (hok : StoreImgOK st' img') (htok : T.ok st' img' tv')
    (hg : Grow x.img img') (hf : Fresh0 x.img img' h 2) (hacc : T.acc x.S tv') :
    MakeStep x { x with st := st', img := img', tv := tv' } ∧ QRep { x with st := st', img := img', tv := tv' } := by
  obtain ⟨hq', hss⟩ := hH.qstep x nd st' img' tv' h hnc hq hi hok htok hg hf
  exact ⟨⟨rfl, rfl, hss, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl, fun _ => hacc⟩, hq'⟩

omit [XHost] in
theorem lp_pts32_mem (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (bytesW .W32 v)
  rw [← ptsW_eq] at h; simp only [bytesW_length, Width.bytes] at h; exact h

omit [XHost] in
theorem lp_lt32_of_dec {st : Store} {h : Nat} (hwf : st.WF) (hd : (st.decodeE h).isSome) : h < 2 ^ 32 := by
  obtain ⟨ent, he⟩ := nodes_of_dec hd
  exact lt32_of_ent hwf he

omit [XHost] in
theorem lp_zext {r : BitVec 64} {e : Nat} (hr : r.toNat = e) (he : e < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = e := zext32_toNat hr he

omit [XHost] in
theorem lp_hi32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.setWidth 32 (pack a b >>> 32) = BitVec.ofNat 32 b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, pack_toNat' ha hb, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  omega

omit [XHost] in
theorem lp_sw_eq {r : BitVec 64} {m : Nat} (hr : r.toNat < 2 ^ 32) (hm : m < 2 ^ 32)
    (h : BitVec.setWidth 32 r = BitVec.ofNat 32 m) : r.toNat = m := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  omega

omit [XHost] in
theorem lp_sw_ne {r : BitVec 64} {m : Nat} (hr : r.toNat < 2 ^ 32)
    (h : (BitVec.setWidth 32 r == BitVec.ofNat 32 m) = false) : r.toNat ≠ m := by
  intro he
  have e : BitVec.setWidth 32 r = BitVec.ofNat 32 m := sw32_of he (he ▸ hr)
  rw [e] at h; simp at h

omit [XHost] in
theorem lp_sat_open3 {α β γ : Type} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    {m : Mem 64} (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F)) :
    ∃ a b c, φ a b c ∧ m ⊨ A ∗ B ∗ (C a b c ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, hh.1, h, hh.2, hk⟩

theorem lp_wpS_open3 {α β γ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    (h : ∀ a b c, φ a b c → X86WP.wpS p Q E s (Satisfies (A ∗ B ∗ (C a b c ∗ F)))) :
    X86WP.wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F))) :=
  fun m hm => let ⟨a, b, c, hφ, hm'⟩ := lp_sat_open3 hm; h a b c hφ m hm'

/-- A maker's give-up (`mkVC`'s `ends`) is the caller's. -/
theorem lp_mk_give {t s0 s'' : MachineData} {a : Int64}
    (h : a = Kraken.Labels.label! "cl_exhausted" ∧ s''.regs.rsp = s0.regs.rsp ∧ s''.regs.r14 = s0.regs.r14 ∧
      s''.regs.r15 = s0.regs.r15 ∧ s''.df = false ∧ Kept s0 s'')
    (h14 : s0.regs.r14 = t.regs.r14) (h15 : s0.regs.r15 = t.regs.r15) (hk : Kept t s0) : GiveUpAt t a s'' := by
  obtain ⟨ha, -, h14e, h15e, hdfe, hke⟩ := h
  exact ⟨by rw [ha]; exact GiveUp.exhausted, h14e.trans h14, h15e.trans h15, hdfe,
    ConLecheX86.Prove.Exit.kept_trans hk hke⟩

/-- `lp_drop h`: from `h : m ⊨ A₁ ∗ (A₂ ∗ (… ∗ R))`, the goal `m ⊨ anyHeap ∗ R`. -/
macro "lp_drop " h:ident : tactic =>
  `(tactic| (have hh := any_first $h; repeat (first | exact hh | replace hh := any_absorb hh)))

end ConLecheX86.Prove.F9.PinsC.SCA
