import ConLecheX86.Prove.F11.Blk.InstallIBModel

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Blk.Part202

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.Blk

/-! ## The model: what `ib_caps_at` answers -/

theorem capsP_fields (p : BlockShape) (i : Nat) (isRec nz : Bool) {ms : MemberShape}
    (hms : p.members[i]? = some ms) :
    (ConLecheX86.Link.Ind.blockCapsAtP p i isRec nz).all = p.memberNames ∧
      (ConLecheX86.Link.Ind.blockCapsAtP p i isRec nz).nparams = p.nP ∧
      (ConLecheX86.Link.Ind.blockCapsAtP p i isRec nz).neverZero = nz ∧
      (ConLecheX86.Link.Ind.blockCapsAtP p i isRec nz).flags = none ∧
      (ConLecheX86.Link.Ind.blockCapsAtP p i isRec nz).nIdx = ms.nIdx ∧
      (ConLecheX86.Link.Ind.blockCapsAtP p i isRec nz).ctors = ms.ctors.map (fun c => c.1.name) := by
  unfold ConLecheX86.Link.Ind.blockCapsAtP
  rw [hms]
  dsimp only
  split
  · rename_i c hc
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
    first
      | (rw [hc]; rfl)
      | simp [hc]
      | rfl
  · rename_i cs _hc
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
    first
      | rfl
      | simp

/-! ## The two descriptor words `ib_caps_at` writes, as the numbers `DescAtG` asks for -/

theorem capsW0_toNat (v : IndCapsH) (hf : v.flags = none) :
    (G2.capsW0 v).toNat =
      4 + 2 ^ 16 * v.eta.toNat + 2 ^ 17 * v.neverZero.toNat + indFlagBits v.flags := by
  rw [hf]
  show (BitVec.ofNat 64 (4 + 2 ^ 16 * v.eta.toNat + 2 ^ 17 * v.neverZero.toNat)).toNat = _
  rw [BitVec.toNat_ofNat]
  cases hb : v.eta <;> cases hc : v.neverZero <;>
    first
      | rfl
      | decide
      | simp [indFlagBits]

/-- **Word 3**: `nparams | nIdx << 32`, as a number, when both halves fit in 32 bits. -/
theorem capsW3_toNat (v : IndCapsH) (hp : v.nparams < 2 ^ 32) (hi : v.nIdx < 2 ^ 32) :
    (G2.capsW3 v).toNat = v.nparams + 2 ^ 32 * v.nIdx := by
  show (BitVec.ofNat 64 (v.nparams + 2 ^ 32 * v.nIdx)).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]

/-! ## The ten conjuncts of `DescAtG`'s IND arm -/

/-- A counted list in one entry of the word record (`ListIn`'s third disjunct), which is where the `all` and
`ctors` lists of a descriptor made at area 0 live: `ib_caps_at` writes them into the room, and the call hands
the room's two new runs to the callee as two entries of `W`. -/
theorem listIn_wr {b : Blk} {R : RO} {W : WR} {L : BitVec 64} {ws : List (BitVec 64)}
    {hs : List Handle} (hc : (L, ws) ∈ W) (h : LpsAt hs ws) : ListIn b R W L hs :=
  Or.inr (Or.inr ⟨(L, ws), hc, rfl, h⟩)

/-- **The descriptor of the new IND constant**, from the words the block and `ib_caps_at` wrote. Word 1 is
the block's two `movl`s, word 2 its `movq` of the member's level-parameter list, words 0, 3, 4 and 5 are
`ib_caps_at`'s; word 6 (the projection table) and word 7 are not read at area 0. -/
theorem descAtG_ind_of {b : Blk} {R : RO} {W : WR} {dw : List (BitVec 64)} {cv : CValH}
    {caps : IndCapsH} (hlen : dw.length = 8)
    (h0 : dw.getD 0 0#64 = G2.capsW0 caps) (hfl : caps.flags = none)
    (h1lo : (lo32 dw 1).toNat = cv.name) (h1hi : (hi32 dw 1).toNat = cv.type)
    (h2 : ListIn b R W (dw.getD 2 0#64) cv.lps)
    (h3 : dw.getD 3 0#64 = G2.capsW3 caps)
    (hnp : caps.nparams < 2 ^ 32) (hni : caps.nIdx < 2 ^ 32)
    (h4 : ListIn b R W (dw.getD 4 0#64) caps.all)
    (h5 : ListIn b R W (dw.getD 5 0#64) caps.ctors) :
    DescAtG b R W dw (.indInfo cv caps) := by
  refine ⟨hlen, ?_, h1lo, h1hi, h2, ?_, hnp, hni, h4, h5⟩
  · rw [h0]; exact capsW0_toNat caps hfl
  · rw [h3]; exact capsW3_toNat caps hnp hni

/-- The callee also asks that the constant's names are live; for an IND those are its own level parameters,
every member name of the block and its constructors' names. -/
theorem cInfoLive_ind_of {st : Store} {cv : CValH} {caps : IndCapsH} (hcv : CVLiveN st cv)
    (hall : ∀ n ∈ caps.all, ConLecheX86.Prove.F11.Leaf.LiveNm st n)
    (hct : ∀ n ∈ caps.ctors, ConLecheX86.Prove.F11.Leaf.LiveNm st n) :
    CInfoLive st (.indInfo cv caps) := ⟨hcv, hall, hct⟩

/-! ## The word record extended by the room's two new runs -/

theorem wrCells_append : ∀ (A B : WR), WRCells (A ++ B) = WRCells A ∗ WRCells B
  | [], B => by
    show WRCells B = WRCells [] ∗ WRCells B
    show WRCells B = emp ∗ WRCells B
    rw [SepProp.emp_sepConj]
  | c :: A, B => by
    show (c.1 ↦₆₄* c.2) ∗ WRCells (A ++ B) = ((c.1 ↦₆₄* c.2) ∗ WRCells A) ∗ WRCells B
    rw [wrCells_append A B, SepProp.sepConj_assoc]

theorem wrAcc_append [XHost] : ∀ (A B : WR), WRAcc A → WRAcc B → WRAcc (A ++ B)
  | [], _, _, hB => hB
  | _c :: A, B, hA, hB => ⟨hA.1, wrAcc_append A B hA.2 hB⟩

/-! ## The eight descriptor cells as one word list -/

/-- **The descriptor's eight cells, folded**: `pointsToWords64_cons` is definitional but leaves the addresses
as `a + 8 + 8 + …`, which `hentail` does not cancel; here they are the numerals the stores produced. -/
theorem desc8_cells (a w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) :
    (a ↦₆₄* [w0, w1, w2, w3, w4, w5, w6, w7]) =
      ((a ↦₆₄ w0) ∗ ((a + 8#64) ↦₆₄ w1) ∗ ((a + 16#64) ↦₆₄ w2) ∗ ((a + 24#64) ↦₆₄ w3) ∗
        ((a + 32#64) ↦₆₄ w4) ∗ ((a + 40#64) ↦₆₄ w5) ∗ ((a + 48#64) ↦₆₄ w6) ∗
        ((a + 56#64) ↦₆₄ w7)) := by
  simp only [X86WP.Heap.pointsToWords64_cons, X86WP.Heap.pointsToWords64_nil, SepProp.sepConj_emp]
  rw [show a + 8#64 + 8#64 = a + 16#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show a + 16#64 + 8#64 = a + 24#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show a + 24#64 + 8#64 = a + 32#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show a + 32#64 + 8#64 = a + 40#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show a + 40#64 + 8#64 = a + 48#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show a + 48#64 + 8#64 = a + 56#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

/-! ## The call itself -/

section CallInd

variable [XHost] {W : KView} {K : EnvV → Nat → Bool → KnotH} {I : IndCtx RState}
  {hI : I = indCtxK K I.checkConstantVal false}
  {hN : ∀ S B x, SepProp.NoRO (KCells (KView.withEnv W) S B x)}

end CallInd

section XAcc

open ConLecheX86.Prove.F11.Blk.IIns

theorem ofs_add_part202 (o : BitVec 64) (c d : Nat) :
    o + BitVec.ofNat 64 c + BitVec.ofNat 64 d = o + BitVec.ofNat 64 (c + d) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  lia

theorem wrLay_acc_part202 [XHost] : ∀ (W : WR) (base : BitVec 64) (ws : List (BitVec 64)),
    WRLay base W ws → RdOK base (8 * ws.length) → WRAcc W
  | [], _, _, _, _ => trivial
  | (_q, es) :: rest, base, ws, h, hr => by
    obtain ⟨rfl, tl, rfl, hrest⟩ := h
    simp only [List.length_append] at hr
    simp only [WRAcc]
    refine ⟨?_, wrLay_acc_part202 rest _ tl hrest ?_⟩
    · exact hr.within (by rw [BitVec.sub_self, BitVec.toNat_zero]; lia)
    · exact hr.sub (8 * es.length) (8 * tl.length) (by lia)

end XAcc

end ConLecheX86.Prove.F11.Blk.Part202
