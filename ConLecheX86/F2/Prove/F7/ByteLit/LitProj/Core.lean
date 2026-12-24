import ConLecheX86.F2.Prove.F7.ByteLit.Callees
import ConLecheX86.F2.Prove.F7.ByteLit.Facts
import ConLecheX86.F2.Prove.F7.ByteLit.TailAt
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Facts2
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7.LitProj
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

/-- `lit_proj:` (19 instructions). -/
def b0 : Program := ⸨prog|
lit_proj:
  pushq %rbx
  movl %edx, %ebx
  testq %rsi, %rsi
  jne lit_proj__no
  cmpl $0, 12(%r15,%rbx,4)
  jne lit_proj__byte
  cmpl 8256(%r14), %edi
  jne lit_proj__no
  movq %rbx, %rdi
  callq lit_stored
  testl %eax, %eax
  je cl_decline
  callq str_table_ok
  testl %eax, %eax
  je lit_proj__no
  movl 8(%r15,%rbx,4), %edi
  popq %rbx
  jmp st_mk_bytelit⸩

/-- `lit_proj__byte:` (12 instructions). -/
def b1 : Program := ⸨prog|
lit_proj__byte:
  cmpl 8568(%r14), %edi
  jne lit_proj__no
  movq %rbx, %rdi
  callq lit_stored
  testl %eax, %eax
  je lit_proj__no
  callq byte_table_ok
  testl %eax, %eax
  je lit_proj__no
  movl 8(%r15,%rbx,4), %edi
  popq %rbx
  jmp byte_lit_data⸩

/-- `lit_proj__no:` (3 instructions). -/
def b2 : Program := ⸨prog|
lit_proj__no:
  xorl %eax, %eax
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2

/-! ## The model's runs -/

theorem tab_run {fe : EnvV} {b : Bool} {σ σ' : RState} (h : fe.strTableH σ = .ok (b, σ')) :
    strTableOkH σ.store fe = b ∧ σ' = σ := by
  have h' : (.ok (strTableOkH σ.store fe, σ) : Except Stop (Bool × RState)) = .ok (b, σ') := h
  injection h' with h1; injection h1 with h2 h3; exact ⟨h2, h3.symm⟩

theorem btab_run {fe : EnvV} {b : Bool} {σ σ' : RState} (h : fe.byteTableH σ = .ok (b, σ')) :
    byteTableOkH σ.store fe = b ∧ σ' = σ := by
  have h' : (.ok (byteTableOkH σ.store fe, σ) : Except Stop (Bool × RState)) = .ok (b, σ') := h
  injection h' with h1; injection h1 with h2 h3; exact ⟨h2, h3.symm⟩

section Runs

variable {fe : EnvV} {sn : Handle} {i w : Nat} {σ σ1 σ2 σ3 : RState} {r : Handle}

theorem m_field (hi : i ≠ 0) : Red.litProjHF2 fe sn i w σ = .ok (none, σ) := by
  unfold Red.litProjHF2; rw [ite_eq_right hi]; rfl

theorem m_str_name (hi : i = 0) (hw : w < byteMark) (hn : (sn == fe.wk.get .stringName) = false) :
    Red.litProjHF2 fe sn i w σ = .ok (none, σ) := by
  unfold Red.litProjHF2; rw [ite_eq_left hi, ite_eq_left hw, hn]; rfl

theorem m_str_tab (hi : i = 0) (hw : w < byteMark) (hn : (sn == fe.wk.get .stringName) = true)
    (h1 : litStoredM w fe σ = .ok (true, σ1)) (h2 : fe.strTableH σ1 = .ok (false, σ2)) :
    Red.litProjHF2 fe sn i w σ = .ok (none, σ2) := by
  unfold litStoredM at h1; rw [ite_eq_left hw] at h1
  obtain ⟨ht, rfl⟩ := tab_run h2
  unfold Red.litProjHF2; rw [ite_eq_left hi, ite_eq_left hw, hn]
  show (Red.strLitH fe >>= _) σ = _
  rw [RM.bind_ok h1]
  show (if strTableOkH _ fe = true then _ else _ : RM (Option Handle)) _ = _
  rw [ht]; rfl

theorem m_str_ok (hi : i = 0) (hw : w < byteMark) (hn : (sn == fe.wk.get .stringName) = true)
    (h1 : litStoredM w fe σ = .ok (true, σ1)) (h2 : fe.strTableH σ1 = .ok (true, σ2))
    (h3 : mkEF2 (.strLit (w + byteMark)) σ2 = .ok (r, σ3)) :
    Red.litProjHF2 fe sn i w σ = .ok (some r, σ3) := by
  unfold litStoredM at h1; rw [ite_eq_left hw] at h1
  obtain ⟨ht, rfl⟩ := tab_run h2
  have h3' : Red.mkEF2 (.strLit (w + byteMark)) σ2 = .ok (r, σ3) := h3
  unfold Red.litProjHF2; rw [ite_eq_left hi, ite_eq_left hw, hn]
  show (Red.strLitH fe >>= _) σ = _
  rw [RM.bind_ok h1]
  show (if strTableOkH _ fe = true then _ else _ : RM (Option Handle)) _ = _
  rw [ite_eq_left ht, RM.bind_ok h3']; rfl

theorem m_byte_name (hi : i = 0) (hw : ¬ w < byteMark) (hn : (sn == fe.wk.get .byteArrayName) = false) :
    Red.litProjHF2 fe sn i w σ = .ok (none, σ) := by
  unfold Red.litProjHF2; rw [ite_eq_left hi, ite_eq_right hw, hn]; rfl

theorem m_byte_lit (hi : i = 0) (hw : ¬ w < byteMark) (hn : (sn == fe.wk.get .byteArrayName) = true)
    (h1 : litStoredM w fe σ = .ok (false, σ1)) : Red.litProjHF2 fe sn i w σ = .ok (none, σ1) := by
  unfold litStoredM at h1; rw [ite_eq_right hw] at h1
  unfold Red.litProjHF2; rw [ite_eq_left hi, ite_eq_right hw, hn]
  show (Red.byteLitH fe >>= _) σ = _
  rw [RM.bind_ok h1]; rfl

theorem m_byte_tab (hi : i = 0) (hw : ¬ w < byteMark) (hn : (sn == fe.wk.get .byteArrayName) = true)
    (h1 : litStoredM w fe σ = .ok (true, σ1)) (h2 : fe.byteTableH σ1 = .ok (false, σ2)) :
    Red.litProjHF2 fe sn i w σ = .ok (none, σ2) := by
  unfold litStoredM at h1; rw [ite_eq_right hw] at h1
  obtain ⟨ht, rfl⟩ := btab_run h2
  unfold Red.litProjHF2; rw [ite_eq_left hi, ite_eq_right hw, hn]
  show (Red.byteLitH fe >>= _) σ = _
  rw [RM.bind_ok h1]
  show (if byteTableOkH _ fe = true then _ else _ : RM (Option Handle)) _ = _
  rw [ht]; rfl

theorem m_byte_ok (hi : i = 0) (hw : ¬ w < byteMark) (hn : (sn == fe.wk.get .byteArrayName) = true)
    (h1 : litStoredM w fe σ = .ok (true, σ1)) (h2 : fe.byteTableH σ1 = .ok (true, σ2))
    (h3 : (do Red.byteLitDataHF2 (← Red.bytesOf (w - byteMark))) σ2 = .ok (r, σ3)) :
    Red.litProjHF2 fe sn i w σ = .ok (some r, σ3) := by
  unfold litStoredM at h1; rw [ite_eq_right hw] at h1
  obtain ⟨ht, rfl⟩ := btab_run h2
  unfold Red.litProjHF2; rw [ite_eq_left hi, ite_eq_right hw, hn]
  show (Red.byteLitH fe >>= _) σ = _
  rw [RM.bind_ok h1]
  show (if byteTableOkH _ fe = true then _ else _ : RM (Option Handle)) _ = _
  rw [ite_eq_left ht]
  cases hb : Red.bytesOf (w - byteMark) σ2 with
  | error e =>
    exfalso
    have : (do Red.byteLitDataHF2 (← Red.bytesOf (w - byteMark))) σ2 = .error e := by
      show (do let p ← Red.bytesOf (w - byteMark) σ2; Red.byteLitDataHF2 p.1 p.2 : Except Stop (Handle × RState)) = _
      rw [hb]; rfl
    rw [this] at h3; cases h3
  | ok p =>
    obtain ⟨x, σx⟩ := p
    rw [RM.bind_ok hb] at h3 ⊢
    rw [RM.bind_ok h3]; rfl

end Runs

/-! ## Registers -/

theorem zext32 (v : BitVec 32) : (BitVec.setWidth 64 v).toNat = v.toNat := by
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))

/-- The handle of a name is below `2^32`. -/
theorem nameLt {st : Store} (hwf : st.WF2) {h : Handle} (hd : (st.decodeN h).isSome) : h < 2 ^ 32 := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hd
  have hw : ∃ w, st.viewN? h = some w := by
    have hinv := ConLecheX86.Link.decodeN_inv hn
    cases n with
    | anonymous => exact ⟨_, hinv⟩
    | str _ _ => obtain ⟨_, _, hv, -⟩ := hinv; exact ⟨_, hv⟩
    | num _ _ => obtain ⟨_, hv, -⟩ := hinv; exact ⟨_, hv⟩
  obtain ⟨w, hw⟩ := hw
  exact (handle_bounds hwf.toWF (ConLecheX86.Link.node?_of_viewN hw)).2

/-- A 32-bit compare of a name with a slot of the H area. -/
theorem name_t {r : BitVec 64} {sn N : Handle} {v : BitVec 32} (hr : r.toNat = sn) (hs : sn < 2 ^ 32)
    (hv : v.toNat = N) (h : BitVec.setWidth 32 r = v) : (sn == N) = true := by
  rw [beq_iff_eq, ← hv, ← h, BitVec.toNat_setWidth, hr]; exact (Nat.mod_eq_of_lt hs).symm

theorem name_f {r : BitVec 64} {sn N : Handle} {v : BitVec 32} (hr : r.toNat = sn)
    (hv : v.toNat = N) (h : (BitVec.setWidth 32 r == v) = false) : (sn == N) = false := by
  rw [beq_eq_false_iff_ne] at h ⊢
  intro e
  apply h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, hr, e, hv]
  exact Nat.mod_eq_of_lt (by rw [← hv]; exact v.isLt)

/-! ## A unit of the arena -/

section Unit

variable [XHost]

/-- The access of unit `idx + c / 4` of the arena, `c(%a,%idx,4)`, stays in the arena. -/
theorem unit_acc {a idx : BitVec 64} {n c : Nat} (h : RdOK a (4 * n)) (hi : idx.toNat < 2 ^ 32)
    (hb : idx.toNat + c / 4 < n) (hc : c % 4 = 0) (hc' : c < 2 ^ 32) :
    RdOK (a + idx * 4#64 + BitVec.ofNat 64 c) 4 := by
  refine h.within ?_
  rw [show a + idx * 4#64 + BitVec.ofNat 64 c - a = idx * 4#64 + BitVec.ofNat 64 c by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  simp only [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_mul]; lia

end Unit

/-! ## The cut table -/

section Region

variable [XHost] (V : KView)

inductive Cut | entry

def cuts (nd : Nat) (x : KArgs V LPA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "lit_proj"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (litProjK V nd).args x s ∧ (litProjK V nd).acc x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells V x.S x.B x.x ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗
          ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
          R))
  meas
    | .entry => fun _ => 0

omit [XHost] in
/-- The pushed word given back to the stack area. -/
theorem give_back {lo rsp w1 ra : BitVec 64} {A B R : SepProp} {m : DataMem} (h8 : lo.toNat + 8 ≤ rsp.toNat)
    (hm : m ⊨ A ∗ B ∗ memRegion lo ((rsp - 8#64).toNat - lo.toNat) ∗ ((rsp - 8#64) ↦₆₄ w1) ∗ (rsp ↦₆₄ ra) ∗ R) :
    m ⊨ (rsp ↦₆₄ ra) ∗ ((A ∗ B ∗ memRegion lo (rsp.toNat - lo.toNat)) ∗ R) := by
  have hsub : (rsp - 8#64).toNat = rsp.toNat - 8 := by
    have := rsp.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [memRegion_split_below (n := 8) h8, ← hsub]
  have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_left (pointsTo64_memRegion _ _))))) hm
  xsep hm'

/-- **The answer 0** through the frame of one pushed word. -/
theorem ret0 {nd : Nat} {x : KArgs V LPA} {R : SepProp} {ra : Int64} {t s st : MachineData}
    (σ' : RState) (x' : KImg V) (φ' : Nat) {w1 : BitVec 64}
    (hsp : s.regs.rsp = t.regs.rsp) (h8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hax : st.regs.rax.toBitVec.toNat = 0)
    (hrun : Red.litProjHF2 x.fe x.a.sn x.a.i x.a.w x.σ = .ok (none, σ')) (hrep : KRep V x.fe x' σ')
    (hG : KGeom V x.x x') (hX : x.σ.store.Ext σ'.store) (hΦ : φ' ≤ x.φ)
    (hP : KPadsKept x.σ.store σ'.store x.x.img x'.img)
    (hm : st.dmem ⊨ KCells V x.S x.B x' ∗ ((x.S + 56#64) ↦₆₄ x.lim ∗ (x.S + 64#64) ↦₆₄ BitVec.ofNat 64 φ' ∗
        (x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat) ∗
      memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ w1) ∗
      (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R) :
    (litProjK V nd).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine rmC.out_ret V none σ' x' φ' (by rw [hrsp, hsp]) hdf hsaved hkept
    ⟨hrun, hax, hrep, hG, hX, hΦ, hP⟩ ?_
  rw [← hsp]
  have hm' := Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ _)) (give_back h8 hm)
  simp only [KnotWords, LimitCell, FuelCell, TowerCell, emp_sepConj]
  xsep hm'

/-- **The tail jumps** of `lit_proj`, to a maker of a handle from one handle. -/
theorem jmp1 {nd nt : Nat} (hnt : nt ≤ nd) {m' : ConLecheX86.Prove.F7.N1 → EnvV → Bool → RM Handle} {f : Int64}
    (hc : (rmC V { regs := bytesRegs, res := resH, need := nt } m' fuelTop).Meets 0 f)
    {x : KArgs V LPA} {R : SepProp} {ra : Int64} {t s st : MachineData} (σ' : RState) (x' : KImg V) (φ' : Nat) (b : Handle)
    {w1 : BitVec 64} {M : DataMem → Prop} {T : MachineState → Prop}
    (hT : ∀ st, (litProjK V nd).Outcome 0 x R ra t st → T st)
    (hsp : s.regs.rsp = t.regs.rsp) (h8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hneed : x.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat) (hal : s.regs.rsp.toBitVec.toNat % 16 = 8)
    (h14 : s.regs.r14.toBitVec = x.S) (h15 : s.regs.r15.toBitVec = x.B) (hφt : x.φ ≤ fuelTop)
    (hlim : x.lo.toNat + cStackSlack ≤ x.lim.toNat) (hacc : KAcc V x.S x.B x.x)
    (harea : StackArea x.lo s.regs.rsp.toBitVec)
    (hrsp : st.regs.rsp = s.regs.rsp) (h14' : st.regs.r14 = s.regs.r14) (h15' : st.regs.r15 = s.regs.r15)
    (hdf : st.df = false) (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hregs : st.regs.rdi.toBitVec.toNat = b) (hb : (σ'.store.viewB? b).isSome)
    (hrun : ∀ v σ2, m' ⟨b⟩ x.fe x.e σ' = .ok (v, σ2) →
      Red.litProjHF2 x.fe x.a.sn x.a.i x.a.w x.σ = .ok (some v, σ2)) (hrep : KRep V x.fe x' σ')
    (hG : KGeom V x.x x') (hX : x.σ.store.Ext σ'.store) (hΦ : φ' ≤ x.φ)
    (hP : KPadsKept x.σ.store σ'.store x.x.img x'.img)
    (hm : ∀ m, M m → m ⊨ KCells V x.S x.B x' ∗ ((x.S + 56#64) ↦₆₄ x.lim ∗ (x.S + 64#64) ↦₆₄ BitVec.ofNat 64 φ' ∗
        (x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat) ∗
      memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ w1) ∗
      (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R) :
    ExitS (fun a s' => Runs a s' T) f st M := by
  refine tail_exit_at V hc x x' σ' φ' (⟨b⟩ : ConLecheX86.Prove.F7.N1) some hG hX hΦ hP hT ?_ (hrsp.trans hsp) hsaved hkept
    hdf (by rw [hrsp]; exact hal) ?_ ?_ hrun rfl rfl (fun _ _ _ h => h)
  · intro mm hmm
    rw [hrsp]
    simp only [KnotWords, LimitCell, FuelCell, TowerCell]
    exact give_back h8 (hm mm hmm)
  · refine ⟨?_, ?_, ⟨hregs, hb⟩, hrep, Nat.le_trans hΦ hφt, Nat.le_trans hΦ hφt, hlim, ?_⟩
    · show st.regs.r14.toBitVec = x.S; rw [h14']; exact h14
    · show st.regs.r15.toBitVec = x.B; rw [h15']; exact h15
    · show x.lo.toNat + nt ≤ st.regs.rsp.toBitVec.toNat; rw [hrsp]; lia
  · refine ⟨hacc.of_geom hG, trivial, ?_⟩
    show StackArea x.lo st.regs.rsp.toBitVec; rw [hrsp]; exact harea

end Region
end ConLecheX86.F2.Prove.F7.LitProj
