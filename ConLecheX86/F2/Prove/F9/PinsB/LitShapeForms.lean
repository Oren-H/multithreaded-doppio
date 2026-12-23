import ConLecheX86.F2.Prove.F9.PinsB.LitShapeSmall
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsB.Forms
import ConLecheX86.Prove.F9.Halves
import ConLecheX86.Prove.F11.Iota.LpsSeg
import X86WP.Heap.LendContract
import X86WP.Mech.Conseq
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F9.Pin
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_cons)
open ConLecheX86.Prove.F9.Pin (halves words64_halves lends_words32 halves_length halves_getD noRO_words32)
open ConLecheX86.Prove.F11 (LpsRO)
open ConLecheX86.Prove.F11.Iota.LpsSeg (lends_drop slice_out32)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F9.PinsB.LitShapeRO
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsB

structure CvAR where
  A : BitVec 64
  cv : CValH

def CvAR.ok (x_st : Store) (a : CvAR) : Prop :=
  a.cv.name < 2 ^ 32 ∧ a.cv.type < 2 ^ 32 ∧ ∃ v, x_st.decCV a.cv = some v

variable [XHost]

/-- **The signature** `(rdi = name, rsi = lps, rdx = type)`, the list read-only: `LpsRO A lps`. -/
def cvSigR (need : Nat) : PSig CvAR where
  regs x a t := t.regs.rdi.toBitVec.toNat = a.cv.name ∧ t.regs.rsi.toBitVec = a.A ∧
    t.regs.rdx.toBitVec.toNat = a.cv.type ∧ a.ok x.st
  xcells a := LpsRO a.A a.cv.lps
  xacc _ := True
  need := need

/-- **The contract of `lit_shape_ok`, the list read-only**: `rax` = M4a's `litShapeOkH st cv` (1 or 0); 32 bytes
of stack below the entry's `rsp` (the 24-byte map block handed to `pin_eqe` and `pin_eqe`'s return cell). -/
def litShapeRC : Contract (CArgs CvAR) := pC (cvSigR 32) (fun x a => litShapeOkH x.st a.cv)

end ConLecheX86.F2.Prove.F9.PinsB.LitShapeRO

namespace ConLecheX86.F2.Prove.F9.PinsB.LitShape
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsB

/-- **The table of the code is the model's**: on a store and an H area that stands for the pinned data, the four types
at one level parameter and the name `u` are in their slots, and the answer on handles is `litShapeOkH`. -/
def SlotsTie : Prop := ∀ (st : Store) (hs : List (BitVec 32)) (cv : CValH), st.WF → PinsOK st hs →
  (∃ v, st.decCV cv = some v) → PinSlots st hs ∧ litShapeM st hs cv = litShapeOkH st cv

/-! ## A counted list as a slice of the 32-bit halves of its word list -/

/-- The slice of the counted list at word `o`: the count and `n` names. -/
def cslice (L : LList) (n : Nat) : List (BitVec 32) := ((halves L.lw).drop (2 * L.o)).take (n + 1)

theorem cslice_eq {L : LList} {l : List Handle} (h : ConLecheX86.Prove.F1.Decl.LpsAt L.lw L.lw.length L.o l) :
    l.length < 2 ^ 32 ∧ ∃ vs : List (BitVec 32), vs.map BitVec.toNat = l ∧
      cslice L l.length = BitVec.ofNat 32 l.length :: vs := by
  obtain ⟨hin, hc, hn⟩ := h
  simp only [ConLecheX86.Prove.F1.Decl.lpsWords] at hin
  have hl32 : l.length < 2 ^ 32 := cnt_lt hc
  have hlen : (cslice L l.length).length = l.length + 1 := by
    simp only [cslice, List.length_take, List.length_drop, halves_length]; omega
  have hget : ∀ j, (hj : j < l.length + 1) →
      ((cslice L l.length)[j]'(by omega)).toNat = ConLecheX86.Prove.F1.Decl.u32At L.lw L.o j := by
    intro j hj
    rw [← halves_getD]
    simp only [cslice, List.getElem_take, List.getElem_drop]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [halves_length]; omega), Option.getD_some]
  refine ⟨hl32, (cslice L l.length).tail, ?_, ?_⟩
  · apply List.ext_getElem
    · simp only [List.length_map, List.length_tail, hlen]; omega
    · intro j h1 h2
      simp only [List.getElem_map, List.getElem_tail]
      rw [hget (j + 1) (by omega)]; exact hn j h2
  · have h0 : 0 < (cslice L l.length).length := by omega
    have e0 : (cslice L l.length)[0]'h0 = BitVec.ofNat 32 l.length := by
      apply BitVec.eq_of_toNat_eq
      rw [hget 0 (by omega), hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl32]
    cases hcs : cslice L l.length with
    | nil => rw [hcs] at h0; simp at h0
    | cons c cs =>
      simp only [hcs, List.getElem_cons_zero] at e0
      rw [e0]; rfl

variable [XHost]

/-- The slice, read-only at its place, is the counted list `LpsRO`. -/
theorem cslice_lpsRO {L : LList} {l : List Handle} (h : ConLecheX86.Prove.F1.Decl.LpsAt L.lw L.lw.length L.o l)
    (hacc : L.acc) :
    ((L.lb + BitVec.ofNat 64 (4 * (2 * L.o))) ↦₃₂ᵣ* cslice L l.length) = LpsRO L.addr l := by
  obtain ⟨hl32, vs, hv, he⟩ := cslice_eq h
  have ha : L.lb + BitVec.ofNat 64 (4 * (2 * L.o)) = L.addr := by
    unfold LList.addr; rw [show 4 * (2 * L.o) = 8 * L.o by omega]
  have hin := h.1
  simp only [ConLecheX86.Prove.F1.Decl.lpsWords] at hin
  have hrd : RdOK L.addr (4 * (l.length + 1)) := hacc.sub (8 * L.o) (4 * (l.length + 1)) (by omega)
  rw [he, ha, lpsRO_eq hv hl32 hrd]

/-! ## The list owned: lent for the call -/

/-- A call with the list owned: the small ghost and the word list the counted list lies in. -/
structure OArgs where
  x : SArgs
  L : LList

/-- The cells beside the list. -/
def Beside (x : SArgs) (rsp : BitVec 64) : SepProp :=
  X86WP.Heap.pointsToWords32 x.B x.us ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗ X86WP.Heap.pointsToWords32 (x.S + 8192#64) x.hs ∗
    memRegion x.lo (rsp.toNat - x.lo.toNat)

/-- `litShapeSC` with the list as the slice of its word list. -/
def sliceC : Contract OArgs where
  pre y t := ((y.L.lb + BitVec.ofNat 64 (4 * (2 * y.L.o))) ↦₃₂ᵣ* cslice y.L y.x.cv.lps.length) ∗
    Beside y.x t.regs.rsp.toBitVec
  args y t := litShapeSC.args y.x t ∧ y.x.A = y.L.addr ∧
    ConLecheX86.Prove.F1.Decl.LpsAt y.L.lw y.L.lw.length y.L.o y.x.cv.lps
  post y t _ := ((y.L.lb + BitVec.ofNat 64 (4 * (2 * y.L.o))) ↦₃₂ᵣ* cslice y.L y.x.cv.lps.length) ∗
    Beside y.x t.regs.rsp.toBitVec
  res y t s := litShapeSC.res y.x t s
  ends y t a s := litShapeSC.ends y.x t a s
  acc y t := litShapeSC.acc y.x t ∧ y.L.acc

theorem scells_beside (x : SArgs) (rsp : BitVec 64) :
    SCells x rsp = LpsRO x.A x.cv.lps ∗ Beside x rsp := by
  unfold SCells Beside; ac_rfl

theorem sliceC_meets {e : Int64} (h : litShapeSC.Meets 0 e) : sliceC.Meets 0 e := by
  refine h.refine ?_
  intro y t _ _ hargs hacc _
  obtain ⟨ha, hA, hL⟩ := hargs
  have hc := cslice_lpsRO hL hacc.2
  rw [← hA] at hc
  refine ⟨y.x, emp, ?_, ha, hacc.1, ?_, fun _ hr => hr, fun _ _ he => he⟩
  · show _ ∗ Beside y.x _ ⊢ SCells y.x _ ∗ emp
    rw [sepConj_emp, scells_beside, hc]; exact entails_refl _
  · intro s
    show SCells y.x _ ∗ emp ⊢ _ ∗ Beside y.x _
    rw [sepConj_emp, scells_beside, hc]; exact entails_refl _

/-- The counted list of an owned word list, lent read-only. -/
theorem lends_cslice (L : LList) (n : Nat) :
    Lends (L.lb ↦₆₄* L.lw) ((L.lb + BitVec.ofNat 64 (4 * (2 * L.o))) ↦₃₂ᵣ* cslice L n) := by
  rw [words64_halves]
  exact lends_drop (J := anyHeap) (Lends.mono (lends_words32 L.lb (halves L.lw))
    (slice_out32 L.lb (halves L.lw) (2 * L.o) (n + 1)))

theorem noRO_beside (x : SArgs) (rsp : BitVec 64) : NoRO (Beside x rsp) :=
  NoRO.sepConj (noRO_words32 _ _) (NoRO.sepConj (NoRO.pointsTo64 _ _)
    (NoRO.sepConj (noRO_words32 _ _) (NoRO.memRegion _ _)))

/-- `lit_shape_ok` with the list in an owned word list. -/
def ownedC : Contract OArgs :=
  lendC sliceC (fun y _ => y.L.lb ↦₆₄* y.L.lw) (fun y t => Beside y.x t.regs.rsp.toBitVec)
    (fun y t _ => Beside y.x t.regs.rsp.toBitVec)

theorem ownedC_meets {e : Int64} (h : litShapeSC.Meets 0 e) : ownedC.Meets 0 e :=
  meets_lend (sliceC_meets h) (fun y _ => y.L.lb ↦₆₄* y.L.lw)
    (fun y _ => (y.L.lb + BitVec.ofNat 64 (4 * (2 * y.L.o))) ↦₃₂ᵣ* cslice y.L y.x.cv.lps.length) _ _
    (fun y _ => lends_cslice y.L _) (fun _ _ => entails_refl _)
    (fun y t _ => by
      show _ ∗ Beside y.x t.regs.rsp.toBitVec ⊢ Beside y.x t.regs.rsp.toBitVec ∗ anyHeap
      rw [sepConj_comm]; exact sepConj_mono_right (entails_anyHeap _))
    (fun y t _ => noRO_beside y.x t.regs.rsp.toBitVec)

/-! ## The two contracts in the check form -/

/-- The small ghost of a check's ghost. -/
def smallOf (x : PArgs) (A : BitVec 64) (cv : CValH) : SArgs :=
  ⟨x.S, x.B, x.st, x.img.us, x.hs, x.lim, x.lo, A, cv⟩

/-- The store's cells other than the arena (top and limit words, the three hot tables). -/
def SRest (S : BitVec 64) (img : StoreImg2) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (img.limit - 3)) ∗
    HotCellsApp2 S img.tapp ∗
    HotCellsLam2 S img.tlam ∗
    HotCellsPi2 S img.tpi

/-- The cells of a check that the code does not read. -/
def Unread (x : PArgs) : SepProp := SRest x.S x.img ∗ EnvCells x.S x.e ∗ FuelCell x.S x.f

theorem pcells_split (x : PArgs) (A : BitVec 64) (cv : CValH) (X : SepProp) (rsp : BitVec 64) :
    (PCells x x.f ∗ X ∗ memRegion x.lo (rsp.toNat - x.lo.toNat)) = (X ∗ Beside (smallOf x A cv) rsp) ∗ Unread x := by
  show (((X86WP.Heap.pointsToWords32 x.B x.img.us) ∗ SRest x.S x.img) ∗ EnvCells x.S x.e ∗ FuelCell x.S x.f ∗
      ((x.S + 56#64) ↦₆₄ x.lim) ∗ X86WP.Heap.pointsToWords32 (x.S + 8192#64) x.hs) ∗ X ∗
      memRegion x.lo (rsp.toNat - x.lo.toNat) = _
  unfold Unread Beside smallOf; ac_rfl

/-- The arguments and the access facts of the small contract from a check's. -/
theorem small_args {x : PArgs} {A : BitVec 64} {cv : CValH} {t : MachineData} (hps : PinSlots x.st x.hs)
    (h14 : t.regs.r14.toBitVec = x.S) (h15 : t.regs.r15.toBitVec = x.B)
    (hdi : t.regs.rdi.toBitVec.toNat = cv.name) (hsi : t.regs.rsi.toBitVec = A)
    (hdx : t.regs.rdx.toBitVec.toNat = cv.type) (hn : cv.name < 2 ^ 32) (ht : cv.type < 2 ^ 32)
    (hv : ∃ v, x.st.decCV cv = some v) (hrep : PRep x) (hneed : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat) :
    litShapeSC.args (smallOf x A cv) t :=
  ⟨h14, h15, ⟨hdi, hsi, hdx⟩, ⟨hn, ht, hv⟩, hps, ⟨hrep.img.wf2, hrep.img.arena⟩, hneed, by
    have := hrep.slack; simp only [cSlack] at this; show x.lo.toNat + 48 ≤ x.lim.toNat; omega⟩

theorem small_acc {x : PArgs} {A : BitVec 64} {cv : CValH} {t : MachineData} (h : PAcc x)
    (hsa : StackArea x.lo t.regs.rsp.toBitVec) : litShapeSC.acc (smallOf x A cv) t :=
  ⟨RdOK.of_wr h.1.2.1, (RdOK.of_wr h.1.1).sub 56 8 (by omega), h.2.2, hsa⟩

/-- **`litShapeRC` from the contract on the cells the code reads.** -/
theorem litShapeRC_of_small (htie : SlotsTie) {e : Int64} (h : litShapeSC.Meets 0 e) :
    ConLecheX86.F2.Prove.F9.PinsB.LitShapeRO.litShapeRC.Meets 0 e := by
  refine h.refine ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hn, ht, hv⟩, hrep, hneed⟩ := hargs
  obtain ⟨hpa, -, hsa⟩ := hacc
  obtain ⟨hps, hm⟩ := htie _ _ _ hrep.img.wf hrep.pins hv
  have hsplit := pcells_split y.x y.a.A y.a.cv (LpsRO y.a.A y.a.cv.lps) t.noMem.regs.rsp.toBitVec
  refine ⟨smallOf y.x y.a.A y.a.cv, Unread y.x, ?_, small_args hps h14 h15 hdi hsi hdx hn ht hv hrep hneed,
    small_acc hpa hsa, ?_, ?_, fun _ _ he => he⟩
  · show PCells y.x y.x.f ∗ LpsRO y.a.A y.a.cv.lps ∗ _ ⊢ SCells _ _ ∗ _
    rw [scells_beside]; exact Entails.of_eq hsplit
  · intro s
    show SCells _ _ ∗ _ ⊢ ∃∗ f' : Nat, ⌜f' ≤ y.x.f⌝ ∗ (PCells y.x f' ∗ LpsRO y.a.A y.a.cv.lps ∗ _)
    rw [scells_beside]
    refine entails_trans (Entails.of_eq hsplit.symm) (entails_trans ?_ (sepExists_intro y.x.f))
    exact pure_intro (Nat.le_refl _)
  · rintro s ⟨b, hb, hr⟩
    exact ⟨b, hm.symm.trans hb, hr⟩

/-- **`litShapeC` from the contract on the cells the code reads.** -/
theorem litShapeC_of_small (htie : SlotsTie) {e : Int64} (h : litShapeSC.Meets 0 e) :
    ConLecheX86.F2.Prove.F9.PinsB.LitShape.litShapeC.Meets 0 e := by
  refine (ownedC_meets h).refine ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hL, hn, ht, hv⟩, hrep, hneed⟩ := hargs
  obtain ⟨hpa, hla, hsa⟩ := hacc
  obtain ⟨hps, hm⟩ := htie _ _ _ hrep.img.wf hrep.pins hv
  have hsplit := pcells_split y.x y.a.L.addr y.a.cv (y.a.L.lb ↦₆₄* y.a.L.lw) t.noMem.regs.rsp.toBitVec
  refine ⟨⟨smallOf y.x y.a.L.addr y.a.cv, y.a.L⟩, Unread y.x, ?_,
    ⟨small_args hps h14 h15 hdi hsi hdx hn ht hv hrep hneed, rfl, hL.1⟩, ⟨small_acc hpa hsa, hla⟩, ?_, ?_,
    fun _ _ he => he⟩
  · show PCells y.x y.x.f ∗ (y.a.L.lb ↦₆₄* y.a.L.lw) ∗ _ ⊢ (_ ∗ Beside _ _) ∗ _
    exact Entails.of_eq hsplit
  · intro s
    show ((y.a.L.lb ↦₆₄* y.a.L.lw) ∗ Beside _ _) ∗ _ ⊢ ∃∗ f' : Nat, ⌜f' ≤ y.x.f⌝ ∗
      (PCells y.x f' ∗ (y.a.L.lb ↦₆₄* y.a.L.lw) ∗ _)
    refine entails_trans (Entails.of_eq hsplit.symm) (entails_trans ?_ (sepExists_intro y.x.f))
    exact pure_intro (Nat.le_refl _)
  · rintro s ⟨b, hb, hr⟩
    exact ⟨b, hm.symm.trans hb, hr⟩

end ConLecheX86.F2.Prove.F9.PinsB.LitShape
