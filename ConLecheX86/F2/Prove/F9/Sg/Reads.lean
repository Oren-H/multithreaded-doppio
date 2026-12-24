import ConLecheX86.F2.Prove.F9.Sg.Calls
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinModel

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open_if_ns ConLecheX86.Prove.Env
open ConLecheX86.Prove.F1.Decl (DeclRd DeclCells DeclImg)
open ConLecheX86.Prove.F9.Pin (PinsOK)
open ConLecheX86.Model.StrGate

namespace ConLecheX86.F2.Prove.F9.Sg

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.F2.Prove.F9.PinsC ConLecheX86.F2.Prove.F9.PinsC.C16

variable [XHost] {A : ArmsIR}

/-- A load fact of the current memory, put in the context for the steps that follow. -/
theorem wpS_rd {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type} (hrd : MemRd (Satisfies P) a w v)
    (k : MemRd (Satisfies P) a w v → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := k hrd

/-- A cell of the view inside the arms' cells. -/
theorem acells_v (S B : BitVec 64) (d : DeclImg) (σ : DS A.C) (g : A.G) :
    ACellsR A S B d σ g ⊢ A.V S B σ g ∗ DeclCells S d := by
  unfold ACellsR
  exact Entails.of_eq (sepConj_comm _ _)

/-! ## The H area -/

omit [XHost] in
theorem slotAddr_eq (S : BitVec 64) (i : Nat) : S + 8192#64 + BitVec.ofNat 64 (4 * i) = slotAddr S i := by
  unfold slotAddr
  rw [BitVec.add_assoc, show (8192#64 : BitVec 64) = BitVec.ofNat 64 8192 from rfl, BitVec.ofNat_add_ofNat]

/-- **The H area through the arms' view**: its 4096 slots stand for the pinned table, may be read, and a load of a
slot gives its word. -/
theorem slots_rd {T : Tables2} (hP : PinsCIR A T) {S B : BitVec 64} {σ : DS A.C} {g : A.G} {lo : BitVec 64}
    (hlo : A.LoOK g lo) (hH : VHeldR A S B σ g) :
    ∃ hs : List (BitVec 32), PinsOK (stOR A σ) hs ∧
      (A.Acc S B → ∀ i n, i + n ≤ 4096 → RdOK (slotAddr S i) (4 * n)) ∧
      ∀ (P R : SepProp) (i : Nat), i < 4096 → (P ⊢ A.V S B σ g ∗ R) →
        MemRd (Satisfies P) (slotAddr S i) .W32 (hs.getD i 0#32) := by
  obtain ⟨x, F, hV, hS, -, hst, -, -, hrep, hacc, -, -⟩ := hP.split S B σ g lo hlo hH
  have hp := hrep.pins
  have hl : x.hs.length = 4096 := hp.1
  refine ⟨x.hs, hst ▸ hp, fun hA i n hi => ?_, fun P R i hi hPV => ?_⟩
  · have h := (hacc hA).2.2.2.1
    rw [hS] at h
    have h2 := h.sub (4 * i) (4 * n) (by rw [hl]; lia)
    rwa [slotAddr_eq] at h2
  · have h1 : P ⊢ (ConLecheX86.Prove.F9.PinsB.HCells S x.hs) ∗ ((StoreCells2 x.B S x.img ∗ T.cells S x.tv ∗
        EnvCells S x.e ∗ FuelCell S x.f ∗ ConLecheX86.Prove.F9.PinsC.LimitCell S x.lim ∗
        ConLecheX86.Prove.F9.PinsC.WalkArea S x.gen x.wb x.ws ∗ ConLecheX86.Prove.Store.LitCell S x.lr ∗
        ConLecheX86.F2.Prove.F9.PinsC.MemoCells S x.num) ∗ F ∗ R) := by
      refine entails_trans hPV (entails_trans (sepConj_mono_left hV) (Entails.of_eq ?_))
      simp only [QCells, hS]
      show _ = _
      ac_rfl
    have h2 := MemRd.of_words32_ix (a := S + 8192#64) (idx := BitVec.ofNat 64 i) (c := 0) (j := i) rfl
      rfl (by rw [BitVec.toNat_ofNat]; lia) rfl h1 (by rw [hl]; exact hi)
    have e : S + 8192#64 + BitVec.ofNat 64 i * 4#64 + BitVec.ofNat 64 0 = slotAddr S i := by
      rw [← slotAddr_eq]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rwa [e] at h2

section Stmt

variable {st : Store} {hs : List (BitVec 32)} {i : Nat} {q : CStmt}

omit [XHost] in
/-- The number of binders of a statement record. -/
theorem stmtW_n (hp : PinsOK st hs) (h : StmtG i q) : (hs.getD i 0#32).toNat = q.tys.length := hp.raw h.2.2.1

omit [XHost] in
/-- The depth of a statement record. -/
theorem stmtW_d (hp : PinsOK st hs) (h : StmtG i q) : (hs.getD (i + 1) 0#32).toNat = q.d := hp.raw h.2.2.2.1

omit [XHost] in
/-- The conclusion of a statement record. -/
theorem stmtW_c (hp : PinsOK st hs) (hc : st.ctx = []) (h : StmtG i q) :
    st.decodeE (hs.getD (i + 2) 0#32).toNat = some q.concl := hp.exprC hc h.2.2.2.2.1

omit [XHost] in
/-- Binder type `j` of a statement record. -/
theorem stmtW_t (hp : PinsOK st hs) (hc : st.ctx = []) (h : StmtG i q) {j : Nat} (hj : j < q.tys.length) :
    st.decodeE (hs.getD (i + 4 + j) 0#32).toNat = some q.tys[j] := by
  have h1 := h.2.2.2.2.2 j hj
  rw [List.getElem?_eq_getElem hj] at h1
  exact hp.exprC hc h1

end Stmt

/-- A handle that decodes to a term is a live term of a state whose store is well formed. -/
theorem live_of_dec {T : Tables2} (hP : PinsCIR A T) {σ : DS A.C} (hw : (stOR A σ).WF2) {h : Handle} {E : Expr}
    (hd : (stOR A σ).decodeE h = some E) : LiveER A σ h := by
  obtain ⟨w, hv⟩ := ConLecheX86.Link.dE_view hd
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, hent, -⟩ := hn
  exact ⟨hP.live_mpr σ _ hw ⟨ent, hent⟩, by rw [hd]; rfl⟩

/-- The store of a state that the view holds is well formed. -/
theorem wf_of_held {T : Tables2} (hP : PinsCIR A T) {S B : BitVec 64} {σ : DS A.C} {g : A.G} {lo : BitVec 64}
    (hlo : A.LoOK g lo) (hH : VHeldR A S B σ g) : (stOR A σ).WF2 := by
  obtain ⟨x, F, -, -, -, hst, -, -, hrep, -, -, -⟩ := hP.split S B σ g lo hlo hH
  rw [← hst]; exact hrep.img.wf2

/-- Nothing of the core is open in a state that the view holds. -/
theorem ctx_of_held {T : Tables2} (hP : PinsCIR A T) {S B : BitVec 64} {σ : DS A.C} {g : A.G} {lo : BitVec 64}
    (hlo : A.LoOK g lo) (hH : VHeldR A S B σ g) : (stOR A σ).ctx = [] := by
  obtain ⟨x, F, -, -, -, hst, -, -, hrep, -, -, -⟩ := hP.split S B σ g lo hlo hH
  rw [← hst]; exact hrep.closed

/-! ## The op blocks of the parsed variants -/

/-- **The records of the parsed variants through the arms' view.** -/
theorem blk_rd {T : Tables2} {W : BitVec 64} (hV : PinsVIR A T W) {S B : BitVec 64} {σ : DS A.C} {g : A.G}
    {lo : BitVec 64} (hlo : A.LoOK g lo) (hH : VHeldR A S B σ g) :
    ∃ recs : List (BitVec 64), ConLecheX86.Prove.F9.PinsC.C16.PinRecsOK σ.pst recs ∧ W.toNat + 8388608 < 2 ^ 64 ∧
      (A.Acc S B → RdOK W (8 * 2048)) ∧
      ∀ (P R : SepProp) (j o : Nat) (w : Width), j < 2048 → o + w.bytes ≤ 8 → (P ⊢ A.V S B σ g ∗ R) →
        MemRd (Satisfies P) (W + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 o) w
          ((recs.getD j 0#64 >>> (8 * o)).setWidth w.bits) := by
  obtain ⟨x, recs, F, hE, hr, hW, hWa, -, -, -, -, -, -, -, -, -⟩ := hV.splitR S B σ g lo hlo hH
  refine ⟨recs, hr, hW, fun hA => RdOK.within_wr (hWa hA) (by rw [BitVec.sub_self]; decide), fun P R j o w hj ho hPV => ?_⟩
  have h1 : P ⊢ (W ↦₆₄* recs) ∗ (QCells x ∗ F ∗ R) := by
    refine entails_trans hPV (entails_trans (sepConj_mono_left hE) (Entails.of_eq ?_))
    ac_rfl
  exact MemRd.of_words64_word h1 ho (by rw [hr.1]; exact hj)

/-- **The op block at a `BlkOK` address**: its words, from word `256 k + 16 + 16 f` of the records. -/
theorem blk_ok {W : BitVec 64} {σ : DS A.C} {k f : Nat} {q : Pins.PinSetH} {r : BitVec 64}
    {recs : List (BitVec 64)} (hr : ConLecheX86.Prove.F9.PinsC.C16.PinRecsOK σ.pst recs) (h : BlkOK A W σ k f q r) :
    ConLecheX86.Prove.Pins.OpBlockOK recs (256 * k + 16 + 16 * f) (q.pins.getD f 0) (q.proofs.getD f [])
      (q.typePins.getD f []) := by
  obtain ⟨-, -, hf, hq⟩ := h
  have hk : k < σ.pst.parsed.size := by
    rcases Nat.lt_or_ge k σ.pst.parsed.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hq; cases hq
  have he : σ.pst.parsed[k] = q := by
    rw [Array.getElem?_eq_getElem hk] at hq; exact Option.some.inj hq
  have h1 := (hr.2.2 k hk).2.2.2.2 f hf
  rwa [he] at h1

omit [XHost] in
/-- The address of word `j` of the op block. -/
theorem blkAddr_word (W : BitVec 64) (k f j : Nat) :
    ConLecheX86.Prove.F9.PinsC.C16.blkAddr W k f + BitVec.ofNat 64 (8 * j) =
      W + BitVec.ofNat 64 (8 * (256 * k + 16 + 16 * f + j)) := by
  unfold ConLecheX86.Prove.F9.PinsC.C16.blkAddr
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  congr 2; lia

/-- **A parsed variant decodes** to its element of the pin list. -/
theorem blk_dec {T : Tables2} {W : BitVec 64} (hV : PinsVIR A T W) {S B : BitVec 64} {σ : DS A.C} {g : A.G}
    {lo : BitVec 64} (hlo : A.LoOK g lo) (hH : VHeldR A S B σ g) {k : Nat} {q : Pins.PinSetH}
    (hq : σ.pst.parsed[k]? = some q) :
    ∃ ps, σ.pins[k]? = some ps ∧ Pins.decSet (stOR A σ) q = some ps := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hds, -, -⟩ := hV.pv S B σ g lo 0 hlo hH
  obtain ⟨hpb, ⟨-, hsz, hdec⟩, -, -⟩ := hds
  have hk : k < σ.pst.parsed.size := by
    rcases Nat.lt_or_ge k σ.pst.parsed.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hq; cases hq
  have he : σ.pst.parsed[k] = q := by
    rw [Array.getElem?_eq_getElem hk] at hq; exact Option.some.inj hq
  have hd := hdec k hk
  rw [he] at hd
  obtain ⟨ps, hps⟩ : ∃ ps, (Pins.pinsOfBuf σ.pst.buf)[k]? = some ps :=
    ⟨_, List.getElem?_eq_getElem (by lia)⟩
  exact ⟨ps, by rw [hpb]; exact hps, by rw [hd]; exact hps⟩

end

end ConLecheX86.F2.Prove.F9.Sg
