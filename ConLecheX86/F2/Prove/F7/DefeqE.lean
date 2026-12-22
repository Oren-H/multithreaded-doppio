import ConLecheX86Text.Version9
import ConLecheX86.F2.Prove.F7.DefeqEntry
import X86WP.Loop.Tactic
import X86WP.Heap.Store
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.DefeqTie
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7eCode
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.Prove.F7.DefeqC
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.DefeqE
open_if_ns ConLecheX86.Prove

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

inductive Cut | entry

def cuts (n : Nat) (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "defeq_e"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (defeqEC V K n).args x s ∧ (defeqEC V K n).acc x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells V x.S x.B x.x ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗
          ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
          R))
  meas
    | .entry => fun _ => 0

omit [XHost] in
/-- A byte store into byte 0 of a word that holds a byte: the word holds the stored byte. -/
theorem putW_byte0 {c : Nat} (hc : c < 256) (v : BitVec 8) :
    putW (BitVec.ofNat 64 c) 0 .W8 v = BitVec.ofNat 64 v.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_putW _ _ _ _ (by decide)]
  have hv := v.isLt
  have e1 : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat]; omega
  have e2 : (BitVec.ofNat 64 v.toNat).toNat = v.toNat := by rw [BitVec.toNat_ofNat]; omega
  rw [e1, e2]
  show c % 2 ^ 0 + v.toNat * 2 ^ 0 + c / 2 ^ 8 * 2 ^ 8 = v.toNat
  rw [Nat.div_eq_of_lt (by omega), Nat.pow_zero]
  omega

omit [XHost] in
theorem bool_lt256 (e : Bool) : e.toNat < 256 := by cases e <;> decide

/-- The ghost of the `defeq` call: the caller's, at fuel `φ`, in the eager tower. -/
abbrev eagerArgs (x : KArgs V HHD) (φ : Nat) : KArgs V HHD :=
  { S := x.S, B := x.B, fe := x.fe, x := x.x, σ := x.σ, φ := φ, e := true, lo := x.lo, lim := x.lim, a := x.a }

/-- **The return**: the pushed `rbx` word given back to the stack area, the tower word back to the caller's. -/
theorem de_ret1 (hKE : ∀ fe n e d a b, (K fe n e).defeqE d a b = (K fe n true).defeq d a b)
    {n : Nat} {x : KArgs V HHD} {R : SepProp} {ra : Int64} {t s st : MachineData}
    (v : Bool) (σ' : RState) (x' : KImg V) (φ' : Nat) {v8 : BitVec 8} {wb : BitVec 64}
    (hsp : s.regs.rsp = t.regs.rsp) (h8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hM : (K x.fe n true).defeq x.a.d x.a.a x.a.b x.σ = .ok (v, σ'))
    (hrax : st.regs.rax.toBitVec.toNat = v.toNat)
    (hrep : KRep V x.fe x' σ') (hgeo : KGeom V x.x x') (hext : x.σ.store.Ext σ'.store) (hφ : φ' ≤ x.φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img)
    (hv : v8.toNat = x.e.toNat)
    (hm : st.dmem ⊨ KCells V x.S x.B x' ∗ ((x.S + 56#64) ↦₆₄ x.lim ∗ (x.S + 64#64) ↦₆₄ BitVec.ofNat 64 φ' ∗
        (x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 v8.toNat) ∗
      memRegion x.lo (s.regs.rsp.toBitVec.toNat - 8 - x.lo.toNat) ∗
      ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ wb) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R) :
    (defeqEC V K n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  rw [hv] at hm
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret V v σ' x' φ' (by rw [hrsp, hsp]) hdf hsaved hkept
    ⟨by show (K x.fe n x.e).defeqE x.a.d x.a.a x.a.b x.σ = _; rw [hKE]; exact hM,
      hrax, hrep, hgeo, hext, hφ, hext_pk⟩ ?_
  rw [← hsp, memRegion_split_below (n := 8) h8]
  have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _)))))) hm
  simp only [KnotWords, LimitCell, FuelCell, TowerCell, emp_sepConj]
  xsep hm'

omit [XHost] in
theorem tw_set (e : Bool) : putW (BitVec.ofNat 64 e.toNat) 0 .W8 1#8 = BitVec.ofNat 64 true.toNat := by
  rw [putW_byte0 (bool_lt256 e)]; rfl

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.DefeqE.code k)
    (hKE : ∀ fe n e d a b, (K fe n e).defeqE d a b = (K fe n true).defeq d a b)
    (n : Nat) (hd : (defeqC V K n).Meets 0 (Kraken.Labels.label! "defeq"))
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V K n x R ra t).Region ((defeqEC V K n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hdx, hla, hlb⟩, hrep, hφn, hφt, hlim, -⟩,
    ⟨hacc, -, harea⟩⟩ := hpre
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  rw [← h14]
  xrun hk
  · xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end V Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept (by xanyR hm)
  · xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end V Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept (by xanyR hm)
  · rename_i hg hf
    have hge : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hg; exact hg
    have htop' : x.φ < 2 ^ 64 := by unfold fuelTop at hφt; omega
    have hφ1 := Defeq.fuel_pos hf htop'
    have h8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlim; omega
    have h16 : x.lo.toNat + 16 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlim; omega
    rw [memRegion_split_below (n := 8) h8, Defeq.fuel_sub1 hφ1 htop']
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 8) (by omega)
    have hr8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64 - 8#64) := by
      have := harea.below (n := 16) h16
      rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 8#64 - 8#64 by bv_omega] at this
    have hal' : (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0 := by omega
    xrun hk
    xcallK hd with (eagerArgs V x (x.φ - 1)) (frame := F1)
    case hmem =>
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [← h14, hr8, tw_set]
      xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs => exact ⟨hdi, hsi, hdx, hla, hlb⟩
    case hrep => exact hrep
    case hn => show x.φ - 1 ≤ n; omega
    case htop => show x.φ - 1 ≤ fuelTop; omega
    case hlo => exact hlim
    case hneed => show x.lo.toNat + 0 + 8 ≤ (s.regs.rsp.toBitVec - 8#64).toNat; omega
    case hacc => exact hacc
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal'
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept (by xanyR hm')))
    case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1' hext1_pk
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    have hd1 : (K x.fe n true).defeq x.a.d x.a.a x.a.b x.σ = .ok (v1, σ1) := hm1
    have hr1 : s1.regs.rax.toBitVec.toNat = v1.toNat := hres1
    have hφ2 : φ1 ≤ x.φ - 1 := hφ1'
    rw [← h14]
    xrun hk
    xend
    rw [h14, putW_byte0 (bool_lt256 true), hr8] at hm
    refine de_ret1 V K hKE v1 σ1 x1 φ1 hsp h8 (by first | rfl | bv_omega) (by first | rfl | exact hdf)
      hsaved hkept hd1 hr1 hrep1 hgeo1 hext1 (by omega) hext1_pk ?_ (by xsep hm)
    generalize x.e = e
    cases e <;> first | rfl | decide
  all_goals first
    | (show RdOK s.regs.rsp.toBitVec 8
       simpa using (harea.guard (slack := 0) (by have := harea.1; omega)).1)

theorem defeq_e_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.DefeqE.code k)
    (hKE : ∀ fe n e d a b, (K fe n e).defeqE d a b = (K fe n true).defeq d a b)
    (n : Nat) (hd : (defeqC V K n).Meets 0 (Kraken.Labels.label! "defeq")) :
    (defeqEC V K n).Meets 0 (Kraken.Labels.label! "defeq_e") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [defeqEC, rmC, KnotWords, LimitCell, FuelCell, TowerCell, BitVec.sub_zero,
    memRegion_zero, emp_sepConj] at hmem
  exact (cuts V K n x R ra t).runs_label
    (fun | .entry => r_entry V K hk hKE n hd x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

/-- **`defeq_e` meets `defeqEC V K n`.** The code the reader reads from the pinned text G7E-2 (`defeq.s`), placed
anywhere in any host program, meets the knot's eager defeq contract at rank `n`, whenever
`defeq` meets its contract at rank `n`: for every model state the bytes stand for, every pair of live expression
handles in `rdi`, `rsi` and depth in `rdx`, in either tower, the call returns `rax` = the value of the slot
`(K fe n e).defeqE d a b`, with the new state's image in memory and the tower word as at the call, or ends at a
give-up (the stack guard, `S_FUEL` exhausted, or `defeq`'s). -/
theorem defeq_e_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version9.fn.defeq k)
    (hKE : ∀ fe n e d a b, (K fe n e).defeqE d a b = (K fe n true).defeq d a b)
    (n : Nat) (hd : (defeqC V K n).Meets 0 (Kraken.Labels.label! "defeq")) :
    (defeqEC V K n).Meets 0 (Kraken.Labels.label! "defeq_e") := by
  obtain ⟨k', hk'⟩ := ConLecheX86.F2.Prove.F7.DefeqTie.at_defeqE hk
  exact defeq_e_meets_code V K hk' hKE n hd

end ConLecheX86.F2.Prove.F7.DefeqE
