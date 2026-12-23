import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinBase
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinModel
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinVarLib
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinGCalls
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.ArmsBase2
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Bridge
import ConLecheX86.F2.Prove.F9.PinsC.DmGuardsIface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllIface
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.PinsV
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.PinsC16.Spec
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR
import ConLecheX86.Hand.F2.Prove.PinsC16.F9.PinsC.DivModPinGCallsR
import ConLecheX86.Hand.F2.Prove.PinsC16.F9.PinsC.PinsVR

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Model.NatPins
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc)
open ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin
open ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinG (qAC qACR qAC_meets qAC_meetsR qLC qC_lend qPass qKeep lends_dc dcOwn_noRO)

namespace ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinRoundsB

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.C16

/-! ## Words of the frame -/

/-- A 32-bit word is the word of the small number it counts. -/
theorem w32_eq {w : BitVec 32} {n : Nat} (h : w.toNat = n) : w = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← h, Nat.mod_eq_of_lt w.isLt]

/-- The `v` word after `addq $1, 96(%rsp)`: the machine's `+ 1` is the model's next round number. -/
theorem vw_succ (k : Nat) : (BitVec.ofNat 64 (k + 1) : BitVec 64) = BitVec.ofNat 64 k + 1#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Four elements from position `j` of a list that is long enough. -/
theorem drop_four {α : Type} (l : List α) (d : α) (j : Nat) (h : j + 4 ≤ l.length) :
    l.drop j = l.getD j d :: l.getD (j + 1) d :: l.getD (j + 2) d :: l.getD (j + 3) d :: l.drop (j + 4) := by
  have g : ∀ m : Nat, m < l.length → l.drop m = l.getD m d :: l.drop (m + 1) := by
    intro m hm
    rw [List.drop_eq_getElem_cons hm, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm,
      Option.getD_some]
  rw [g j (by omega), g (j + 1) (by omega), g (j + 2) (by omega), g (j + 3) (by omega)]

/-- **A list of 32-bit cells split at four consecutive cells** (one statement record of the frame's ST). -/
theorem words32_four (a : BitVec 64) (ws : List (BitVec 32)) (j : Nat) (h : j + 4 ≤ ws.length) :
    X86WP.Heap.pointsToWords32 a ws =
      (X86WP.Heap.pointsToWords32 a (ws.take j) ∗
        ((a + BitVec.ofNat 64 (4 * j)) ↦₃₂ ws.getD j 0#32) ∗
        ((a + BitVec.ofNat 64 (4 * j) + 4#64) ↦₃₂ ws.getD (j + 1) 0#32) ∗
        ((a + BitVec.ofNat 64 (4 * j) + 8#64) ↦₃₂ ws.getD (j + 2) 0#32) ∗
        ((a + BitVec.ofNat 64 (4 * j) + 12#64) ↦₃₂ ws.getD (j + 3) 0#32) ∗
        X86WP.Heap.pointsToWords32 (a + BitVec.ofNat 64 (4 * j) + 16#64) (ws.drop (j + 4))) := by
  have e2 : ∀ b : BitVec 64, b + 4#64 + 4#64 = b + 8#64 := fun b => by bv_omega
  have e3 : ∀ b : BitVec 64, b + 8#64 + 4#64 = b + 12#64 := fun b => by bv_omega
  have e4 : ∀ b : BitVec 64, b + 12#64 + 4#64 = b + 16#64 := fun b => by bv_omega
  conv => lhs; rw [← List.take_append_drop j ws]
  rw [X86WP.Heap.WordList.words32_append, List.length_take, Nat.min_eq_left (by omega),
    drop_four ws 0#32 j h, X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_cons,
    X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_cons, e2, e3, e4]

/-! ## The statement record of the frame as the callee's ghost -/

/-- **The ghost of the call at `i`**: the substituted proof `sp` (`rdi`), the statement record `ST[i]` at
`rsp + 16 i` (`rsi`), its count word, its two hypothesis slots and its equation slot. -/
def dcA (sp : Handle) (fp : BitVec 64) (stS : List (List Handle × Handle)) (stw : List (BitVec 32))
    (i : Nat) : DCArgs where
  sp := sp
  Q := fp + BitVec.ofNat 64 (16 * i)
  nh := (stS.getD i ([], 0)).1.length
  hy := [stw.getD (4 * i + 1) 0#32, stw.getD (4 * i + 2) 0#32]
  eq := stw.getD (4 * i + 3) 0#32

/-- An index inside the left part of an appended list. -/
theorem getD_app_left {α : Type} (l r : List α) (d : α) {m : Nat} (h : m < l.length) :
    (l ++ r).getD m d = l.getD m d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

/-- **The 32-bit compare of the two loop counters** (`cmpl %r13d, %r12d`): both counts are at most 3, so the
comparison of the frame's words is the comparison of the numbers. -/
theorem ult32_small {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.setWidth 32 (BitVec.ofNat 64 a)).ult (BitVec.setWidth 32 (BitVec.ofNat 64 b)) =
      decide (a < b) := by
  have ea : (BitVec.setWidth 32 (BitVec.ofNat 64 a)).toNat = a := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have eb : (BitVec.setWidth 32 (BitVec.ofNat 64 b)).toNat = b := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  simp only [BitVec.ult, ea, eb]

/-- **The frame's ST and SP words as ONE list at the frame's base** (ST is 12 words = 48 bytes), so that the
scaled-index load `movl 48(%rsp,%r12,4), %edi` of `SP[i]` is a cell of the list the rule library looks in. -/
theorem frame_words (fp : BitVec 64) (stw spw : List (BitVec 32)) (h : stw.length = 12) :
    (X86WP.Heap.pointsToWords32 fp stw ∗ X86WP.Heap.pointsToWords32 (fp + 48#64) spw) =
      X86WP.Heap.pointsToWords32 fp (stw ++ spw) := by
  rw [X86WP.Heap.WordList.words32_append, h]

/-- An index in the right part of an appended list. -/
theorem getD_app_right {α : Type} (l r : List α) (d : α) (m n : Nat) (h : n = l.length + m) :
    (l ++ r).getD n d = r.getD m d := by
  subst h
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_add_right _ _), show l.length + m - l.length = m from by omega]

theorem shl4_addr {u : BitVec 64} {i : Nat} (h : u = BitVec.ofNat 64 i) (hi : 16 * i < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 u <<< 4) = BitVec.ofNat 64 (16 * i) := by
  subst h
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- **The loop counter after `addl $1, %r12d`**. -/
theorem add1_r12 {u : BitVec 64} {i : Nat} (h : u = BitVec.ofNat 64 i) (hi : i + 1 < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 u + 1#32) = BitVec.ofNat 64 (i + 1) := by
  subst h
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- **The frame with its ST and SP words as one list** (the form the two loops' regions work in). -/
theorem frame_cells_app (fp : BitVec 64) (stw spw : List (BitVec 32)) (off : BitVec 64) (ns np : BitVec 32)
    (vw : BitVec 64) (h : stw.length = 12) :
    FrameCells fp stw spw off ns np vw =
      X86WP.Heap.pointsToWords32 fp (stw ++ spw) ∗ ((fp + 80#64) ↦₆₄ off) ∗ ((fp + 88#64) ↦₃₂ ns) ∗
        ((fp + 92#64) ↦₃₂ np) ∗ ((fp + 96#64) ↦₆₄ vw) := by
  rw [FrameCells, ← frame_words fp stw spw h, sepConj_assoc]

theorem dcHyps_eq {ws : List (BitVec 32)} {stS : List (List Handle × Handle)} {i : Nat} (sp : Handle)
    (fp : BitVec 64) (hnh : (stS.getD i ([], 0)).1.length ≤ 2)
    (hwj : ∀ j, j < (stS.getD i ([], 0)).1.length →
      (ws.getD (4 * i + 1 + j) 0#32).toNat = (stS.getD i ([], 0)).1.getD j 0) :
    dcHyps (dcA sp fp stS ws i) = (stS.getD i ([], 0)).1 := by
  simp only [dcA, dcHyps]
  rcases hy : (stS.getD i ([], 0)).1 with _ | ⟨a1, r1⟩
  · simp only [List.length_nil, List.take_zero, List.map_nil]
  · rcases r1 with _ | ⟨a2, r2⟩
    · have e1 := hwj 0 (by rw [hy]; simp)
      rw [hy, show 4 * i + 1 + 0 = 4 * i + 1 from by omega] at e1
      simp only [List.length_cons, List.length_nil, List.take_succ_cons, List.take_zero,
        List.map_cons, List.map_nil, List.cons.injEq, and_true]
      simpa using e1
    · rcases r2 with _ | ⟨a3, r3⟩
      · have e1 := hwj 0 (by rw [hy]; simp)
        have e2 := hwj 1 (by rw [hy]; simp)
        rw [hy, show 4 * i + 1 + 0 = 4 * i + 1 from by omega] at e1
        rw [hy, show 4 * i + 1 + 1 = 4 * i + 2 from by omega] at e2
        simp only [List.length_cons, List.length_nil, List.take_succ_cons, List.take_zero,
          List.map_cons, List.map_nil, List.cons.injEq, and_true]
        exact ⟨by simpa using e1, by simpa using e2⟩
      · exfalso; rw [hy] at hnh; simp only [List.length_cons] at hnh; omega

/-- **The statement record `i` split off the frame's ST words**, as the owned cells `ConLecheX86.Prove.F9.PinsC.C16.DCOwn` the two callees take
(`dm_cert_check` owns it for the call; `dm_cert_guard` gets it lent read-only, `lends_dc`). -/
theorem st_record {ws : List (BitVec 32)} {stS : List (List Handle × Handle)} {i : Nat} (sp : Handle)
    (fp : BitVec 64) (hlen : 4 * i + 4 ≤ ws.length)
    (hw0 : (ws.getD (4 * i) 0#32).toNat = (stS.getD i ([], 0)).1.length) :
    X86WP.Heap.pointsToWords32 fp ws =
      ConLecheX86.Prove.F9.PinsC.C16.DCOwn (dcA sp fp stS ws i) ∗
        (X86WP.Heap.pointsToWords32 fp (ws.take (4 * i)) ∗
          X86WP.Heap.pointsToWords32 (fp + BitVec.ofNat 64 (16 * i) + 16#64) (ws.drop (4 * i + 4))) := by
  have e16 : 4 * (4 * i) = 16 * i := by omega
  rw [words32_four fp ws (4 * i) (by omega), e16, w32_eq hw0]
  simp only [ConLecheX86.Prove.F9.PinsC.C16.DCOwn, dcA, X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil, sepConj_emp,
    show ∀ b : BitVec 64, b + 4#64 + 4#64 = b + 8#64 from fun b => by bv_omega]
  ac_rfl

/-- The entry's `rsp` from the frame's base. -/
theorem fp_eq {t s : MachineData} (hsp : s.regs.rsp.toBitVec = fpOf t) :
    t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 136#64 := by
  rw [hsp]; bv_omega

variable [XHost] {A : ArmsIR}

/-- The stack facts at a cut after the entry (`rsp` = the frame's base): the frame and the pushes may be read and
written, the callees' stack area below the return cell. -/
theorem stk_of {x : AArgsR A RecK} {t s : MachineData} (hargs : (divModCR A).args x t)
    (hacc : (divModCR A).acc x t) (hsp : s.regs.rsp.toBitVec = fpOf t) :
    X86WP.RdOK s.regs.rsp.toBitVec 144 ∧ X86WP.WrOK s.regs.rsp.toBitVec 144 ∧
      StackArea x.lo (s.regs.rsp.toBitVec - 8#64) ∧ StackAt 0 (s.regs.rsp.toBitVec - 8#64) ∧
      x.lo.toNat + 1904 ≤ (s.regs.rsp.toBitVec - 8#64).toNat := by
  obtain ⟨-, -, -, -, hneed⟩ := hargs
  obtain ⟨-, hsa⟩ := hacc
  simp only [calleeNeed] at hneed
  have hrt := t.regs.rsp.toBitVec.isLt
  have ht := fp_eq hsp
  have e136 : t.regs.rsp.toBitVec - BitVec.ofNat 64 136 = s.regs.rsp.toBitVec := by rw [ht]; bv_omega
  have e144 : t.regs.rsp.toBitVec - BitVec.ofNat 64 144 = s.regs.rsp.toBitVec - 8#64 := by rw [ht]; bv_omega
  have hs : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 136 := by
    rw [hsp]; simp only [fpOf, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hs8 : (s.regs.rsp.toBitVec - 8#64).toNat = t.regs.rsp.toBitVec.toNat - 144 := by
    rw [← e144]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hg := (hsa.guard (slack := 136) (by omega))
  unfold StackAt at hg
  rw [e136] at hg
  have hb := hsa.below (n := 144) (by omega)
  rw [e144] at hb
  exact ⟨hg.1, hg.2, hb, hb.guard (by omega), by rw [hs8]; omega⟩

/-! ## The store facts of a cut, and the literal flags of a callee's ghost -/

/-- **The pin invariants (with the store's `WF`) at any state of the call** — `PinsVI.pv` gives them beside the
view's split, for every state whose layout admits the stack bottom. -/
theorem pinsDSOK_of {T : Tables2} {W : BitVec 64} (hV : PinsVIR A T W) (S B : BitVec 64) (σ : DS A.C) (g : A.G)
    (lo : BitVec 64) (h : A.LoOK g lo) (hH : VHeldR A S B σ g) : PinsDSOKR A σ := by
  obtain ⟨y, F, hy⟩ := hV.pv S B σ g lo 0 h hH
  exact hy.2.2.2.2.2.2.2.2.1

/-- **The environment of a state**, from the concrete cells' split (`PinsCI.split`, `QRep.okv`). -/
theorem envOKV_of {T : Tables2} (hP : PinsCIR A T) (S B : BitVec 64) (σ : DS A.C) (g : A.G) (lo : BitVec 64)
    (h : A.LoOK g lo) (hH : VHeldR A S B σ g) : ∃ env, EnvOKV (stOR A σ) (A.fv σ g) env := by
  obtain ⟨xq, F, -, -, -, hst, hVq, -, hrep, -, -, -⟩ := hP.split S B σ g lo h hH
  refine ⟨xq.env, ?_⟩
  rw [← hst, ← hVq]
  exact hrep.okv

/-- **The literal flags of a callee's ghost at a cut are the loop's flags** (`DivModPinModel.flOf_eq` with the
store facts of the cut: `PinsVI` for `WF`, `PinsCI.split` for the environment, `GrowsExt` with `Keep.grows` for
the extension of the entry's store). -/
theorem flOf_cut {T : Tables2} {W : BitVec 64} (hP : PinsCIR A T) (hV : PinsVIR A T W) (hGE : GrowsExt A)
    {x : AArgsR A RecK} {cv : CValH} {v : Handle} {hh : ReducibilityHint} {N : Name} {f : Nat} {σ : DS A.C}
    {g : A.G} (hlo0 : A.LoOK x.g x.lo) (hkp : Keep A x cv v hh N f σ g) (hH : VHeldR A x.S x.B σ g) {β : Type}
    (y : AArgsR A β) (hyS : y.σ = σ) (hyg : y.g = g) (hyl : y.lo = x.lo) : flOfR A y = flOfR A x := by
  obtain ⟨env₀, h₀⟩ := hkp.env0
  obtain ⟨env, hen⟩ := envOKV_of hP x.S x.B σ g x.lo hkp.lo hH
  have hfv : fvxR A y = fvxR A x := by rw [fvxR, hyS, hyg]; exact hkp.fv
  refine DivModPinModel.flOf_eq (env₀ := env₀) (env := env) A x y hfv hkp.wf0
    (by rw [hyS]; exact (pinsDSOK_of hV x.S x.B σ g x.lo hkp.lo hH).2.2.2.toWF) h₀ ?_ ?_
  · rw [hyS]; exact hkp.fv ▸ hen
  · rw [hyS]; exact Keep.ext A hGE hkp

/-- **`dm_cert_check` with the stack need `n`** (`dmCertCheckC A` is this at `ConLecheX86.Prove.F9.PinsC.C16.dmNeed`, by `rfl`). -/
def dmCertCheckCn (A : ArmsIR) (n : Nat) : Contract (AArgsR A DCArgs) :=
  amXCR A
    { regs := fun y t => t.regs.rdi.toBitVec.toNat = y.a.sp ∧ t.regs.rsi.toBitVec = y.a.Q ∧ y.a.hy.length = 2 ∧
        y.a.nh ≤ 2 ∧ ExprNode (stOR A y.σ) y.a.sp ∧ (∀ h ∈ dcHyps y.a, ExprNode (stOR A y.σ) h) ∧
        ExprNode (stOR A y.σ) y.a.eq.toNat
      res := resZ, need := n }
    ConLecheX86.Prove.F9.PinsC.C16.DCOwn (fun a => RdOK a.Q 16) (dmCertCheckMR A)

theorem dmCertCheckCn_need (A : ArmsIR) : dmCertCheckCn A ConLecheX86.Prove.F9.PinsC.C16.dmNeed = dmCertCheckCR A := rfl

/-! ## The regions -/

section Regions

variable {T : Tables2} {W : BitVec 64} {k : Nat} (hk : XInfixAt code k)
  (x : AArgsR A RecK) (cv : CValH) (v : Handle) (hh : ReducibilityHint)
  (R : SepProp) (ra : Int64) (t : MachineData) (hargs : (divModCR A).args x t) (hacc : (divModCR A).acc x t)
  (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)

include hk hargs hacc in
theorem r_next (N : Name) (f : Nat) (σ : DS A.C) (g : A.G) (stS : List (List Handle × Handle)) (kr : Nat)
    (stw spw : List (BitVec 32)) (np : BitVec 32) :
    (cuts A T W x cv v hh R ra t).Region ((divModCR A).Outcome 0 x R ra t)
      (.next N f σ g stS kr stw spw np) := by
  xenter hk
  obtain ⟨⟨hsp, h14, h15, hdf, hkept, hbx⟩, hkp, hk8, hst, hsw8, hlen, hwhole, hExO⟩ := hpre
  obtain ⟨-, hwr, -, -, -⟩ := stk_of hargs hacc hsp
  simp only [MemC, StackCells, FrameCells] at hmem ⊢
  rw [← hsp] at hmem ⊢
  xrun hk
  xcut (.variant N f σ g stS (kr + 1) stw spw np)
  · exact ⟨⟨hsp, h14, h15, hdf, hkept, hbx⟩, hkp, by omega, hst, hsw8, hlen, hwhole, hExO⟩
  · simp only [MemC, StackCells, FrameCells]
    rw [← hsp, vw_succ kr]
    xsep hm
  · simp only [rb]; omega

include hk hargs hacc hal in
/-- **`cc i`**: the certificate check loop, one `dm_cert_check` per element of `checkDivModCertsH`. -/
theorem r_cc (hP : PinsCIR A T) (hV : PinsVIR A T W) (hFL : FvLift A) (hGE : GrowsExt A) (nC : Nat)
    (hnC : nC ≤ 1904)
    (hDCC : (dmCertCheckCn A nC).Meets 0 (Kraken.Labels.label! "dm_cert_check"))
    (N : Name) (f : Nat) (σ : DS A.C) (g : A.G) (stS : List (List Handle × Handle)) (kr : Nat)
    (q : Pins.PinSetH) (sps : List Handle) (stw spw : List (BitVec 32)) (i : Nat) :
    (cuts A T W x cv v hh R ra t).Region ((divModCR A).Outcome 0 x R ra t)
      (.cc N f σ g stS kr q sps stw spw i) := by
  xenter hk
  obtain ⟨⟨hsp, h14, h15, hdf, hkept, hbx⟩, hkp, ⟨hk8, hpar, hrbp, hst, hspok, hsplen⟩, hlen, h12r, h13r,
    himin, hwhole, hExO⟩ := hpre
  have hEx := hExO.hEx
  obtain ⟨hrd, hwr, hsa8, hstk8, hroom⟩ := stk_of hargs hacc hsp
  obtain ⟨h14t, h15t, -, hlo0, -⟩ := hargs
  obtain ⟨⟨hA, hdacc⟩, -⟩ := hacc
  have h14S : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  have h15B : s.regs.r15.toBitVec = x.B := by rw [h15]; exact h15t
  simp only [MemC, StackCells, ACellsR] at hmem ⊢
  rw [frame_cells_app _ stw spw _ _ _ _ hst.1] at hmem ⊢
  rw [← hsp] at hmem ⊢
  have hH : VHeldR A x.S x.B σ g := vheld_ofR A hmem (by xent)
  have hs3 : stS.length ≤ 3 := hst.2.1
  have hwlen : (stw ++ spw).length = 20 := by rw [List.length_append, hst.1, hspok.1]
  xrun hk
  ·
    rename_i hge
    rw [h12r, h13r, ult32_small (by omega) (by omega)] at hge
    simp only [decide_eq_false_iff_not, Nat.not_lt] at hge
    have hieq : i = min stS.length sps.length := by omega
    xcut (.len N f σ g stS kr q sps stw spw)
    · exact ⟨⟨hsp, h14, h15, hdf, hkept, hbx⟩, hkp, ⟨hk8, hpar, hrbp, hst, hspok, hsplen⟩, hlen,
        hieq ▸ hwhole, hExO⟩
    · simp only [MemC, StackCells, ACellsR]
      rw [frame_cells_app _ stw spw _ _ _ _ hst.1, ← hsp]
      xsep hm
    · simp only [rb]; omega
  ·
    rename_i hlt
    rw [h12r, h13r, ult32_small (by omega) (by omega)] at hlt
    simp only [decide_eq_true_eq] at hlt
    have h12n : s.regs.r12.toBitVec.toNat = i := by
      rw [h12r, BitVec.toNat_ofNat]; omega
    have hiS : i < stS.length := by omega
    have hiP : i < sps.length := by omega
    have h12l : stw.length = 12 := hst.1
    have h8l : spw.length = 8 := hspok.1
    obtain ⟨hnh, hw0, hwj, hweq⟩ := hst.2.2 i hiS
    have hA0 : ((stw ++ spw).getD (4 * i) 0#32).toNat = (stS.getD i ([], 0)).1.length := by
      rw [getD_app_left stw spw _ (by omega)]; exact hw0
    have hAj : ∀ j, j < (stS.getD i ([], 0)).1.length →
        ((stw ++ spw).getD (4 * i + 1 + j) 0#32).toNat = (stS.getD i ([], 0)).1.getD j 0 := by
      intro j hj
      rw [getD_app_left stw spw _ (by omega)]; exact hwj j hj
    have hAe : ((stw ++ spw).getD (4 * i + 3) 0#32).toNat = (stS.getD i ([], 0)).2 := by
      rw [getD_app_left stw spw _ (by omega)]; exact hweq
    have hsp' : ((stw ++ spw).getD (s.regs.r12.toBitVec.toNat + 12) 0#32).toNat = sps.getD i 0 := by
      rw [h12n, getD_app_right stw spw _ i _ (by omega)]
      exact hspok.2.2 i hiP
    have hdcH : dcHyps (dcA (sps.getD i 0) s.regs.rsp.toBitVec stS (stw ++ spw) i) =
        (stS.getD i ([], 0)).1 := dcHyps_eq _ _ hnh hAj
    have hQ : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r12.toBitVec <<< 4) =
        BitVec.ofNat 64 (16 * i) := shl4_addr h12r (by omega)
    xrun hk
    xcallHe hDCC with
      (⟨x.S, x.B, x.d, σ, g, x.lo, dcA (sps.getD i 0) s.regs.rsp.toBitVec stS (stw ++ spw) i⟩ :
        AArgsR A DCArgs) (frame := F)
    case hd => decide
    case hmem =>
      simp only [dmCertCheckCn, amXCR, ACellsR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
        memRegion_zero]
      rw [st_record (sps.getD i 0) s.regs.rsp.toBitVec (by omega) hA0]
      xnormt
      xent
    case hal =>
      show s.regs.rsp.toBitVec.toNat % 16 = 0
      have := hal; rw [fp_eq hsp] at this; bv_omega
    case hdf => exact hdf
    case hargs =>
      simp only [dmCertCheckCn, amXCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨h14S, h15B, ⟨hsp', ?_, rfl, hnh, (hEx i hlt).1, ?_, ?_⟩, hkp.lo, ?_⟩
      · simp only [dcA]; rw [hQ]
      · rw [hdcH]; exact (hEx i hlt).2.1
      · simp only [dcA]; rw [hAe]; exact (hEx i hlt).2.2
      · show x.lo.toNat + nC ≤ (s.regs.rsp.toBitVec - 8#64).toNat
        exact Nat.le_trans (Nat.add_le_add_left hnC _) hroom
    case hacc =>
      simp only [dmCertCheckCn, amXCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨hA, hdacc⟩, ?_, hsa8⟩
      simp only [dcA]
      exact hrd.within (by simp only [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; omega)
    case hstk => simp only [Reg64s.get64]; exact hstk8
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14 h15 hkept, by xdrop hm'⟩))
    case hret =>
    intro s2 _
    simp only [dmCertCheckCn, amXCR]
    refine wpS_open2 (fun bv p hp => ?_)
    obtain ⟨hm1, hres1, hg1⟩ := hp
    rw [DivModPinModel.dmCertCheckM_eq] at hm1
    obtain ⟨hcore, hpeq⟩ := DivModPinModel.liftC_ok hm1
    have hfvq : fvxR A (⟨x.S, x.B, x.d, σ, g, x.lo,
        dcA (sps.getD i 0) s.regs.rsp.toBitVec stS (stw ++ spw) i⟩ : AArgsR A DCArgs) = fvxR A x := hkp.fv
    have hflq : flOfR A (⟨x.S, x.B, x.d, σ, g, x.lo,
        dcA (sps.getD i 0) s.regs.rsp.toBitVec stS (stw ++ spw) i⟩ : AArgsR A DCArgs) = flOfR A x :=
      flOf_cut hP hV hGE hlo0 hkp hH _ rfl rfl rfl
    simp only [hfvq, hflq] at hcore
    rw [hdcH] at hcore
    simp only [dcA] at hcore
    rw [hAe] at hcore
    have hgi : stS.getD i ([], 0) = stS[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiS, Option.getD_some]
    have hs' : stS[i]? = some ((stS.getD i ([], 0)).1, (stS.getD i ([], 0)).2) := by
      rw [hgi, List.getElem?_eq_getElem hiS]
    have hp' : sps[i]? = some (sps.getD i 0) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiP, Option.getD_some]
    have hpst : p.1.pst = σ.pst := by rw [hpeq]
    have hkp2 : Keep A x cv v hh N f p.1 p.2 := by
      refine ⟨hkp.hrec, hkp.f8, hkp.fN, hkp.dN, hkp.vD, hkp.wf0, hkp.env0, ?_, A.grows_trans hkp.grows hg1,
        A.lo_grows _ _ _ _ _ hg1 hkp.lo, ?_⟩
      · rw [hpeq]; conv => lhs; rw [hkp.same]
      · have hfv2 : A.fv p.1 p.2 = A.fv σ g := by
          obtain ⟨c, hc⟩ : ∃ c, p.1 = { σ with core := c } := ⟨p.1.core, hpeq⟩
          rw [hc] at hg1 ⊢
          exact hFL σ g c p.2 hg1
        rw [hfv2]; exact hkp.fv
    xrun hk
    ·
      rename_i hz
      simp only [resZ, afterCall] at hres1
      have hbv : bv = false := by
        cases bv
        · rfl
        · exact absurd hz (hres1.mpr rfl)
      subst hbv
      xcut (.next N f p.1 p.2 stS kr stw spw (npW sps))
      · refine ⟨⟨hsp, h14, h15, ?_, hkept, hbx⟩, hkp2, hk8, hst, hspok.1, hlen, ?_, (hExO.grows hGE hg1).stmts⟩
        · rfl
        · rw [hwhole, DivModPinModel.cc_false _ hs' hp' hcore, DivModPinModel.contA_false, hpst]
          rfl
      · simp only [ACellsR] at hm
        simp only [MemC, StackCells, ACellsR]
        rw [← hsp, frame_cells_app _ stw spw _ _ _ _ hst.1,
          st_record (sps.getD i 0) s.regs.rsp.toBitVec (by omega) hA0]
        xsep hm
      · simp only [rb]; omega
    ·
      rename_i hnz
      simp only [resZ, afterCall] at hres1
      have hbv : bv = true := by
        cases bv
        · exact absurd (hres1.mp (by simpa using hnz)) (by simp)
        · rfl
      subst hbv
      xcut (.cc N f p.1 p.2 stS kr q sps stw spw (i + 1))
      · refine ⟨⟨hsp, h14, h15, ?_, hkept, hbx⟩, hkp2,
          ⟨hk8, hpst ▸ hpar, hrbp, hst, hspok, hsplen⟩, hlen, ?_, h13r, by omega, ?_, hExO.grows hGE hg1⟩
        · rfl
        · exact add1_r12 h12r (by omega)
        · rw [hpst, hwhole, DivModPinModel.cc_true _ hs' hp' hcore]
      · simp only [ACellsR] at hm
        simp only [MemC, StackCells, ACellsR]
        rw [← hsp, frame_cells_app _ stw spw _ _ _ _ hst.1,
          st_record (sps.getD i 0) s.regs.rsp.toBitVec (by omega) hA0]
        xsep hm
      · simp only [rb]; omega

include hk hargs hacc hal in
/-- **`cg i`**: the certificate guard loop, one `dm_cert_guard` per element of `certsGuardH`. The callee is a
CHECK (`qC`): it leaves the state alone and only grows the layout, so the loop goes on at the same `σ`. -/
theorem r_cg (hP : PinsCIR A T) (hV : PinsVIR A T W) (hGE : GrowsExt A)
    (hTno : ∀ S vi, SepProp.NoRO (T.cells S vi))
    (hDCG : (dmCertGuardC T).Meets 0 (Kraken.Labels.label! "dm_cert_guard"))
    (N : Name) (f : Nat) (σ : DS A.C) (g : A.G) (stS : List (List Handle × Handle)) (kr : Nat)
    (q : Pins.PinSetH) (sps : List Handle) (stw spw : List (BitVec 32)) (i : Nat) :
    (cuts A T W x cv v hh R ra t).Region ((divModCR A).Outcome 0 x R ra t)
      (.cg N f σ g stS kr q sps stw spw i) := by
  xenter hk
  obtain ⟨⟨hsp, h14, h15, hdf, hkept, hbx⟩, hkp, ⟨hk8, hpar, hrbp, hst, hspok, hsplen⟩, hlen, h12r, h13r,
    himin, hwhole, hExO⟩ := hpre
  have hEx := hExO.hEx
  obtain ⟨hrd, hwr, hsa8, hstk8, hroom⟩ := stk_of hargs hacc hsp
  obtain ⟨h14t, h15t, -, hlo0, -⟩ := hargs
  obtain ⟨⟨hA, hdacc⟩, -⟩ := hacc
  have h14S : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  have h15B : s.regs.r15.toBitVec = x.B := by rw [h15]; exact h15t
  simp only [MemC, StackCells, ACellsR] at hmem ⊢
  rw [frame_cells_app _ stw spw _ _ _ _ hst.1] at hmem ⊢
  rw [← hsp] at hmem ⊢
  have hH : VHeldR A x.S x.B σ g := vheld_ofR A hmem (by xent)
  have hs3 : stS.length ≤ 3 := hst.2.1
  have hwlen : (stw ++ spw).length = 20 := by rw [List.length_append, hst.1, hspok.1]
  have hzl : (stS.zip sps).length = min stS.length sps.length := List.length_zip ..
  xrun hk
  ·
    rename_i hge
    rw [h12r, h13r, ult32_small (by omega) (by omega)] at hge
    simp only [decide_eq_false_iff_not, Nat.not_lt] at hge
    xcut (.attempt N f σ g stS kr q sps stw spw)
    · refine ⟨⟨hsp, h14, h15, hdf, hkept, hbx⟩, hkp, ⟨hk8, hpar, hrbp, hst, hspok, hsplen⟩, hlen, h13r, ?_, hExO⟩
      rw [hwhole, DivModPinModel.cg_stop _ (by omega)]
    · simp only [MemC, StackCells, ACellsR]
      rw [← hsp, frame_cells_app _ stw spw _ _ _ _ hst.1]
      xsep hm
    · simp only [rb]; omega
  ·
    rename_i hlt
    rw [h12r, h13r, ult32_small (by omega) (by omega)] at hlt
    simp only [decide_eq_true_eq] at hlt
    have h12n : s.regs.r12.toBitVec.toNat = i := by
      rw [h12r, BitVec.toNat_ofNat]; omega
    have hiS : i < stS.length := by omega
    have hiP : i < sps.length := by omega
    have h12l : stw.length = 12 := hst.1
    have h8l : spw.length = 8 := hspok.1
    obtain ⟨hnh, hw0, hwj, hweq⟩ := hst.2.2 i hiS
    have hA0 : ((stw ++ spw).getD (4 * i) 0#32).toNat = (stS.getD i ([], 0)).1.length := by
      rw [getD_app_left stw spw _ (by omega)]; exact hw0
    have hAj : ∀ j, j < (stS.getD i ([], 0)).1.length →
        ((stw ++ spw).getD (4 * i + 1 + j) 0#32).toNat = (stS.getD i ([], 0)).1.getD j 0 := by
      intro j hj
      rw [getD_app_left stw spw _ (by omega)]; exact hwj j hj
    have hAe : ((stw ++ spw).getD (4 * i + 3) 0#32).toNat = (stS.getD i ([], 0)).2 := by
      rw [getD_app_left stw spw _ (by omega)]; exact hweq
    have hsp' : ((stw ++ spw).getD (s.regs.r12.toBitVec.toNat + 12) 0#32).toNat = sps.getD i 0 := by
      rw [h12n, getD_app_right stw spw _ i _ (by omega)]
      exact hspok.2.2 i hiP
    have hdcH : dcHyps (dcA (sps.getD i 0) s.regs.rsp.toBitVec stS (stw ++ spw) i) =
        (stS.getD i ([], 0)).1 := dcHyps_eq _ _ hnh hAj
    have hQ : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r12.toBitVec <<< 4) =
        BitVec.ofNat 64 (16 * i) := shl4_addr h12r (by omega)
    have hQAC := qAC_meetsR A hP (qC_lend hDCG hTno (fun c => ConLecheX86.Prove.F9.PinsC.C16.DCOwn c.a) (fun c => lends_dc c.a))
    xrun hk
    xcallHe hQAC with
      (⟨x.S, x.B, x.d, σ, g, x.lo, dcA (sps.getD i 0) s.regs.rsp.toBitVec stS (stw ++ spw) i⟩ :
        AArgsR A DCArgs) (frame := F)
    case hd => decide
    case hmem =>
      simp only [qACR, ACellsR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero]
      rw [st_record (sps.getD i 0) s.regs.rsp.toBitVec (by omega) hA0]
      xnormt
      xent
    case hal =>
      show s.regs.rsp.toBitVec.toNat % 16 = 0
      have := hal; rw [fp_eq hsp] at this; bv_omega
    case hdf => exact hdf
    case hargs =>
      simp only [qACR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨h14S, h15B, ?_, hkp.lo, ?_⟩
      · intro xq hxst hxV
        refine ⟨hsp', ?_, rfl, hnh, ?_, ?_, ?_⟩
        · simp only [dcA]; rw [hQ]
        · rw [hxst]; exact (hEx i hlt).1
        · rw [hxst, hdcH]; exact (hEx i hlt).2.1
        · simp only [dcA]; rw [hxst, hAe]; exact (hEx i hlt).2.2
      · show x.lo.toNat + (sigDC T).need ≤ (s.regs.rsp.toBitVec - 8#64).toNat
        simp only [sigDC]
        omega
    case hacc =>
      simp only [qACR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨hA, hdacc⟩, ?_, hsa8⟩
      simp only [sigDC, dcA]
      exact hrd.within (by simp only [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; omega)
    case hstk => simp only [Reg64s.get64]; exact hstk8
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14 h15 hkept, by xdrop hm'⟩))
    case hret =>
    intro s2 hres
    simp only [qACR] at hres ⊢
    obtain ⟨xq, b, hxst, hxV, hxrep, hxb, hxres⟩ := hres
    refine ConLecheX86.Prove.F9.Decl.wpS_open1 (fun g' hg' => ?_)
    obtain ⟨hgr, hfvg, hlog⟩ := hg'
    have hxV' : xq.V = A.fv σ g := hxV
    have hxVx : xq.V = fvxR A x := hxV'.trans hkp.fv
    have hwf0 : (stOR A x.σ).WF := hkp.wf0
    have hwfs : (stOR A σ).WF := by rw [← hxst]; exact hxrep.img.wf
    obtain ⟨env₀, h₀⟩ := hkp.env0
    have henv : EnvOKV (stOR A σ) (fvxR A x) xq.env := by
      have h := hxrep.okv; rw [hxst, hxVx] at h; exact h
    have henv0 : EnvOKV (stOR A σ) (A.fv σ g) xq.env := by
      have h := hxrep.okv; rw [hxst, hxV'] at h; exact h
    have hRq : xq.V.ovl = [] → ConLecheX86.Link.ResOK xq.env xq.st := by
      intro hovl
      rw [hxV'] at hovl
      rw [hxst]
      exact hP.res x.S x.B σ g hH xq.env henv0 hovl
    have hfl : flOfR A x = (natLitStored xq.env, strLitKept xq.env, byteLitStored xq.env) := by
      unfold flOfR
      exact DivModPinModel.flags_eq hwf0 h₀ henv (Keep.ext A hGE hkp)
    have hmodel := DivModPinModel.divModCertGuardH_of (s := σ.core) xq
      (dcA (sps.getD i 0) s.regs.rsp.toBitVec stS (stw ++ spw) i) hxst.symm
      hxrep.img.wf2 hxrep.okv hRq hfl hxb
    rw [hxVx, hdcH] at hmodel
    simp only [dcA] at hmodel
    rw [hAe] at hmodel
    have hgi : stS.getD i ([], 0) = stS[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiS, Option.getD_some]
    have hs' : stS[i]? = some ((stS.getD i ([], 0)).1, (stS.getD i ([], 0)).2) := by
      rw [hgi, List.getElem?_eq_getElem hiS]
    have hp' : sps[i]? = some (sps.getD i 0) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiP, Option.getD_some]
    have hzi : (stS.zip sps)[i]? = some (((stS.getD i ([], 0)).1, (stS.getD i ([], 0)).2), sps.getD i 0) :=
      DivModPinModel.zip_getElem? hs' hp'
    have hkp' : Keep A x cv v hh N f σ g' := by
      refine ⟨hkp.hrec, hkp.f8, hkp.fN, hkp.dN, hkp.vD, hkp.wf0, hkp.env0, hkp.same, A.grows_trans hkp.grows hgr, hlog, ?_⟩
      rw [hfvg]; exact hkp.fv
    simp only [resB, afterCall] at hxres
    xrun hk
    ·
      rename_i hz
      have hbv : b = false := by
        cases b
        · rfl
        · rw [hxres] at hz; exact absurd hz (by decide)
      subst hbv
      xcut (.next N f σ g' stS kr stw spw (npW sps))
      · refine ⟨⟨hsp, h14, h15, ?_, hkept, hbx⟩, hkp', hk8, hst, hspok.1, hlen, ?_, hExO.stmts⟩
        · rfl
        · rw [hwhole, DivModPinModel.cg_false _ hzi hmodel, DivModPinModel.contG_false]
          rfl
      · simp only [ACellsR] at hm
        simp only [MemC, StackCells, ACellsR]
        rw [← hsp, frame_cells_app _ stw spw _ _ _ _ hst.1,
          st_record (sps.getD i 0) s.regs.rsp.toBitVec (by omega) hA0]
        xsep hm
      · simp only [rb]; omega
    ·
      rename_i hnz
      have hbv : b = true := by
        cases b
        · rw [hxres] at hnz; exact absurd hnz (by decide)
        · rfl
      subst hbv
      xcut (.cg N f σ g' stS kr q sps stw spw (i + 1))
      · refine ⟨⟨hsp, h14, h15, ?_, hkept, hbx⟩, hkp',
          ⟨hk8, hpar, hrbp, hst, hspok, hsplen⟩, hlen, ?_, h13r, by omega, ?_, hExO⟩
        · rfl
        · exact add1_r12 h12r (by omega)
        · rw [hwhole, DivModPinModel.cg_true _ hzi hmodel]
      · simp only [ACellsR] at hm
        simp only [MemC, StackCells, ACellsR]
        rw [← hsp, frame_cells_app _ stw spw _ _ _ _ hst.1,
          st_record (sps.getD i 0) s.regs.rsp.toBitVec (by omega) hA0]
        xsep hm
      · simp only [rb]; omega

end Regions

end

end ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinRoundsB
