import ConLecheX86.F2.Prove.F7.WhnfCore
import ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts
import ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode
import ConLecheX86.Hand.Prove.F7.WcFill

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

open ConLecheX86.Hand.Model.ProjLazy

/-- The code of `whnf_core_ua__wm`'s block after its loop. -/
def ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.restWm : Program := ⸨prog|
  movq 32(%rbp), %rdi
  cmpb $6, (%r15,%rdi,4)
  jne whnf_core_ua__nl
  subq $4, 64(%r14)
  jb cl_exhausted
  movl 8(%r15,%rdi,4), %edi
  movl $1, %esi
  cmpq %r12, %rsi
  je whnf_core_ua__peel_end
  cmpb $6, (%r15,%rdi,4)
  jne whnf_core_ua__peel_end⸩

theorem ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.u_wm_eq :
    ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.u_wm =
      ConLecheX86.Hand.Prove.F5.InlineLoopsC.fillBlk "whnf_core_ua__wm" ++
        ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.restWm := rfl

namespace ConLecheX86.F2.Prove.F7.WhnfCore
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore
open_if_ns ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F7.WhnfCore.R1Aux

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : Lim2)

omit [XHost] in
/-- Written cells in front of a buffer's rest are the buffer of both lists. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.buf_join (a : BitVec 64) (as ws : List (BitVec 32))
    (sz : Nat) :
    (ConLecheX86.Prove.Store.pointsToWords32 a as ∗
      Buf (a + BitVec.ofNat 64 (4 * as.length)) ws (sz - 4 * as.length)) = Buf a (as ++ ws) sz := by
  have e1 : a + BitVec.ofNat 64 (4 * as.length) + BitVec.ofNat 64 (4 * ws.length) =
      a + BitVec.ofNat 64 (4 * (as ++ ws).length) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, List.length_append, Nat.mul_add]
  have e2 : sz - 4 * as.length - 4 * ws.length = sz - 4 * (as ++ ws).length := by
    rw [List.length_append]; omega
  simp only [Buf, ConLecheX86.Prove.Store.pointsToWords32_append, e1, e2, sepConj_assoc]

omit [XHost] in
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.appArgsAccS_acc (st : Store) : ∀ (h : Handle) (acc : List Handle),
    Red.appArgsAccS st h acc = (Red.appArgsAccS st h []).map (· ++ acc) := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro acc
    rw [Red.appArgsAccS.eq_def st h acc, Red.appArgsAccS.eq_def st h []]
    rcases hv : st.viewE? h with _ | v
    · simp
    · cases v with
      | app f y =>
        simp only
        by_cases hf : f < h
        · simp only [hf, ite_true]
          rw [ih f hf (y :: acc), ih f hf [y]]
          cases Red.appArgsAccS st f [] <;> simp
        · simp [hf]
      | _ => simp

/-- The memory assertion of a wp weakened by an entailment. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.wpS_ent {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P P' : SepProp} (h : P ⊢ P')
    (hw : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono h hm) hw

omit [XHost] in
/-- `S_FUEL`'s test before a step of 4 (`subq $4; jb`): no borrow means at least 4. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.fuel_pos4 {φ : Nat} (h : (BitVec.ofNat 64 φ).ult 4#64 = false)
    (h2 : φ < 2 ^ 64) : 4 ≤ φ := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at h
  omega

omit [XHost] in
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.fuel_sub4 {φ : Nat} (h1 : 4 ≤ φ) (h2 : φ < 2 ^ 64) :
    BitVec.ofNat 64 φ - 4#64 = BitVec.ofNat 64 (φ - 4) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 16000000 in
/-- **The region of `.wm`** (`i` cells left to fill from `cur`, `ws` written): the fill loop on `rcx` to its end,
then the tests of the head's value into `.nl`, a give-up, `.pe` or `.pl`. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.r_wm {k0 : Nat}
    (hk : XInfixAt ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.uaPre k0) (nua n : Nat)
    (y : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData)
    (σ : RState) (x : KImg (KView.withEnv W)) (φ v k : Nat) (ws : List (BitVec 32)) (i cur : Nat) :
    (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.cuts W K nua n y R ra t).Region
      ((ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaC (KView.withEnv W) K nua n).Outcome 0 y R ra t)
      (.wm σ x φ v k ws i cur) := by
  intro s hpre m hmem
  obtain ⟨hEnt, ⟨hsp, hbp, h14, h15, hdf, hkept⟩, hStp, hHK, hacc, hbl, hbx, hcx, hdx, hsi, h13, h12, hnum, hi1,
    hik, happ, hlv, hlc⟩ := hpre
  have hE := hEnt
  obtain ⟨hal, ⟨hS14, hB15, ⟨-, -, hliv⟩, -, -, -, hslk, -⟩, ⟨-, -, harea⟩, hlimt⟩ := hE
  have hwf := hStp.1.1.wf
  have hk7 := hk
  simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.uaPre] at hk7
  have hbw := X86WP.infix_append_right (X86WP.infix_append_left hk7)
  rw [ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.u_wm_eq] at hbw
  have hbm := X86WP.infix_append_right hk7
  rw [List.length_append, ← Nat.add_assoc] at hbm
  obtain ⟨kw, hbw, hbm⟩ : ∃ kw, XInfixAt (ConLecheX86.Hand.Prove.F5.InlineLoopsC.fillBlk "whnf_core_ua__wm" ++
      ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.restWm) kw ∧
      XInfixAt ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.u_peel_l (kw + ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.u_wm.length) :=
    ⟨_, hbw, hbm⟩
  have hslack : y.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslk; omega
  have ht120 : 120 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hfb := R1Aux.fb_toNat ht120
  have hpkN : (pk t []).toNat = t.regs.rsp.toBitVec.toNat - 120 := by rw [pk_nil]; exact hfb
  have h4 := bufSz_ge k
  have hpk := (pk t []).isLt
  have hbz : bufSz k < 2 ^ 64 := by omega
  have e1 := BitVec.toNat_sub (pk t []) (BitVec.ofNat 64 (bufSz k))
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbz] at e1
  have hbbN : (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t k).toNat = (pk t []).toNat - bufSz k := by
    simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb]; omega
  have hlobb : y.lo.toNat ≤ (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t k).toNat := by omega
  obtain ⟨l, hm⟩ := sat_sepExists.1 hmem
  obtain ⟨⟨h16, h24, h32⟩, hm⟩ := sat_pure_sepConj.1 hm
  refine ConLecheX86.Hand.Prove.F7.WcFill.fill_exit_rspC (KView.withEnv W) hbw
    (e := kw + ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.u_wm.length) ?he y x σ φ emp
    (ConLecheX86.Prove.F7.WhnfCore.Fr ra t y.a.d false l [] ∗
      Buf (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t k + BitVec.ofNat 64 (4 * i)) ws (bufSz k - 4 * i) ∗ R)
    cur (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t k) i ?hmem ?h15 hcx hsi hdx hi1 hnum ?hbuf ?hwr hStp.1 hacc
    ?hret m hm
  case he =>
    rw [ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.u_wm_eq, List.length_append, Nat.add_assoc]
  case hmem =>
    simp only [KAt]
    rw [hsp]
    xent
  case h15 => rw [h15]; exact hB15
  case hbuf => omega
  case hwr =>
    refine harea.2.2.within ?_
    rw [BitVec.toNat_sub_of_le (by simp only [BitVec.le_def]; omega)]
    omega
  case hret =>
    intro s' args hargs hlen
    simp only [ConLecheX86.Hand.Prove.F5.InlineLoopsC.fillOut]
    have hall : Red.appArgsAccS σ.store y.a.i [] = some (args ++ ws.map BitVec.toNat) := by
      rw [← happ, ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.appArgsAccS_acc, hargs]; rfl
    have hliv' : ∀ c ∈ args ++ ws.map BitVec.toNat, LiveE σ.store c :=
      appArgs_live hwf y.a.i [] _ hall (by simp)
    have hal32 : ∀ a ∈ args, a < 2 ^ 32 := fun a ha => (hliv' a (List.mem_append_left _ ha)).lt32 hwf
    have hmapA : (args.map (BitVec.ofNat 32)).map BitVec.toNat = args := by
      rw [List.map_map]
      conv => rhs; rw [← List.map_id args]
      exact List.map_congr_left (fun a ha => by
        simp only [Function.comp, BitVec.toNat_ofNat, id]; exact Nat.mod_eq_of_lt (hal32 a ha))
    have hws' : (args.map (BitVec.ofNat 32) ++ ws).length = k := by
      simp only [List.length_append, List.length_map]; omega
    obtain ⟨wsF, hwsF⟩ : ∃ wsF, wsF = args.map (BitVec.ofNat 32) ++ ws := ⟨_, rfl⟩
    rw [← hwsF] at hws'
    have hallF : Red.appArgsAccS σ.store y.a.i [] = some (wsF.map BitVec.toNat) := by
      rw [hall, hwsF, List.map_append, hmapA]
    have hlivF : ∀ c ∈ wsF, LiveE σ.store c.toNat := by
      intro c hc
      rw [hwsF] at hc
      rcases List.mem_append.1 hc with hc | hc
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hal32 a ha)]
        exact hliv' a (List.mem_append_left _ ha)
      · exact hliv' _ (List.mem_append_right _ (List.mem_map.2 ⟨c, hc, rfl⟩))
    have hrep := hStp.1
    obtain ⟨tv, htv⟩ := Option.isSome_iff_exists.mp (show (σ.store.viewE? v).isSome = true from hlv)
    obtain ⟨htag, -, -, -, -⟩ := live_facts2 hrep.1 htv
    have hv3 := live_units3 hrep.1 htv
    have hS' : y.S = s.regs.r14.toBitVec := by rw [h14, hS14]
    have hB' : y.B = s.regs.r15.toBitVec := by rw [h15, hB15]
    have hSw : WrOK s.regs.r14.toBitVec 4096 := hS' ▸ hacc.1.1
    have hB1 : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [← hB']; exact hacc.1.2.1
    have hdv : l.w32.toNat < x.img.us.length := by omega
    have hdv2 : l.w32.toNat + 2 < x.img.us.length := by omega
    have hφ64 : φ < 2 ^ 64 := by
      have := hStp.2.2.2.2; have := hEnt.2.1.2.2.2.2.2.1; unfold fuelTop at this; omega
    have hk64 : k < 2 ^ 64 := by rw [← h12]; exact BitVec.isLt _
    obtain ⟨hsr, hsw⟩ : StackAt 120 t.regs.rsp.toBitVec := harea.guard hslack
    have hfr : fb t = t.regs.rsp.toBitVec - BitVec.ofNat 64 120 := rfl
    rw [← hfr, ← hbp] at hsr hsw
    refine ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.wpS_ent (P' := ConLecheX86.Prove.F7.WhnfCore.Fr ra t y.a.d false l [] ∗
      Buf (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t k) wsF (bufSz k) ∗
      (KCells (KView.withEnv W) y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗
        memRegion y.lo ((ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t k).toNat - y.lo.toNat)) ∗ R) ?_ ?_
    · rw [hwsF, ← ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.buf_join, List.length_map, hlen]
      simp only [KAt]
      rw [hsp]
      xent
    simp only [ConLecheX86.Prove.F7.WhnfCore.Fr, LocCells, Buf, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    rw [← hbp]
    simp only [hS', hB']
    xstep 3
    ·
      rename_i h6
      rw [h32] at h6
      have hnl := notlam_of_tag (tag8u_ne htag (by decide) h6)
      xcut (.nl σ x φ v wsF)
      · refine ⟨hEnt, ⟨?_, hbp, h14, h15, by first | rfl | exact hdf, Kept.intro⟩, hStp, hHK, hacc, h32, ?_, ?_, ?_, hlivF,
          hallF, ⟨tv, htv, hnl⟩, ?_⟩
        · rw [hws']; exact hsp
        · rw [hws']; exact h13
        · rw [hws']; exact h12
        · rw [hws']; omega
        · rw [hws']; exact hbl
      · simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.MemB]
        rw [hws']
        refine sat_sepExists.2 ⟨l, sat_pure_sepConj.2 ⟨⟨h16, h24, h32⟩, ?_⟩⟩
        simp only [ConLecheX86.Prove.F7.WhnfCore.Fr, LocCells, Buf, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
        rw [← hbp]
        simp only [hS', hB']
        xsep hm
      · first | omega | (simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.cuts]; omega)
    ·
      rename_i h6
      rw [h32] at h6
      obtain ⟨ty, body, rfl⟩ := lam_of_tag (tag8u_eq htag (by decide) h6)
      have hdi1 := lam_body_unit hrep.1 htv h32
      obtain ⟨-, hlb⟩ := lam_kids_live hwf htv
      obtain ⟨bv, hbv⟩ := Option.isSome_iff_exists.mp (show (σ.store.viewE? body).isSome = true from hlb)
      obtain ⟨htagb, -, -, -, -⟩ := live_facts2 hrep.1 hbv
      have hbu3 := live_units3 hrep.1 hbv
      have hdil1 : (BitVec.setWidth 64 (x.img.us.getD (l.w32.toNat + 2) 0#32)).toNat < x.img.us.length := by
        rw [hdi1]; omega
      have hPl : ∀ s₂ : MachineData, s₂.regs.rsp = s.regs.rsp → s₂.regs.rbp.toBitVec = fb t →
          s₂.regs.r14 = t.regs.r14 → s₂.regs.r15 = t.regs.r15 → s₂.df = false → Kept t s₂ →
          s₂.regs.rdi.toBitVec.toNat = body → s₂.regs.rsi.toBitVec.toNat = 1 →
          s₂.regs.r13.toBitVec = ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t k → s₂.regs.r12.toBitVec.toNat = k →
          s₂.regs.rbx.toBitVec.toNat = y.a.i → 4 ≤ φ → ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.PlP W K nua n y t σ x (φ - 4) v wsF body 1 s₂ := by
        intro s₂ g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g12 g11
        refine ⟨φ, ty, body, hEnt, ⟨?_, g2, g3, g4, g5, g6⟩, hStp, by omega, hHK, hacc, ?_, g7, g8, ?_, ?_, Nat.le_refl _,
          ?_, hlb, hlivF, hallF, htv, rfl, g12⟩
        · rw [g1, hws']; exact hsp
        · rw [hws']; exact hbl
        · rw [hws']; exact g9
        · rw [hws']; exact g10
        · rw [hws']; omega
      have hk0 : 1 ≤ k := by omega
      clear e1 hbbN hlobb hpkN hfb h4 hpk hbz ht120 hslack hik hslk hlimt hbl
      xrun hk
      ·
        xend
        exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, by first | rfl | exact hdf, Kept.intro⟩,
          end_any hm (by xent)⟩
      ·
        rename_i hf4 hrc
        have hk1 : 1 = k := by
          have := congrArg BitVec.toNat hrc
          rw [h12] at this; exact this
        have hφ4 := ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.fuel_pos4 hf4 hφ64
        xcut (.pe σ x (φ - 4) v wsF body 1)
        · exact ⟨hPl _ rfl hbp h14 h15 (by first | rfl | exact hdf) Kept.intro hdi1 rfl h13 h12 hbx hφ4, Or.inl (by rw [hws']; exact hk1)⟩
        · simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.MemB]
          rw [hws']
          refine sat_sepExists.2 ⟨l, sat_pure_sepConj.2 ⟨⟨h16, h24, h32⟩, ?_⟩⟩
          simp only [ConLecheX86.Prove.F7.WhnfCore.Fr, LocCells, Buf, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell,
            TowerCell]
          rw [← hbp]
          simp only [hS', hB']
          rw [ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.fuel_sub4 hφ4 hφ64] at hm
          xsep hm
        · first | omega | (simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.cuts]; omega)
      ·
        rename_i hf4 hne h6b
        rw [hdi1] at h6b
        have hnl := notlam_of_tag (tag8u_ne htagb (by decide) h6b)
        have hk1 : 1 ≠ k := by
          intro he
          have : s.regs.r12.toBitVec = 1#64 := BitVec.eq_of_toNat_eq (by rw [h12, ← he]; rfl)
          rw [this] at hne; simp at hne
        have hφ4 := ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.fuel_pos4 hf4 hφ64
        xcut (.pe σ x (φ - 4) v wsF body 1)
        · exact ⟨hPl _ rfl hbp h14 h15 (by first | rfl | exact hdf) Kept.intro hdi1 rfl h13 h12 hbx hφ4, Or.inr ⟨by omega, bv, hbv, hnl⟩⟩
        · simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.MemB]
          rw [hws']
          refine sat_sepExists.2 ⟨l, sat_pure_sepConj.2 ⟨⟨h16, h24, h32⟩, ?_⟩⟩
          simp only [ConLecheX86.Prove.F7.WhnfCore.Fr, LocCells, Buf, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell,
            TowerCell]
          rw [← hbp]
          simp only [hS', hB']
          rw [ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.fuel_sub4 hφ4 hφ64] at hm
          xsep hm
        · first | omega | (simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.cuts]; omega)
      ·
        rename_i hf4 hne h6b
        rw [hdi1] at h6b
        obtain ⟨ty2, body2, rfl⟩ := lam_of_tag (tag8u_eq htagb (by decide) h6b)
        have hk1 : 1 ≠ k := by
          intro he
          have : s.regs.r12.toBitVec = 1#64 := BitVec.eq_of_toNat_eq (by rw [h12, ← he]; rfl)
          rw [this] at hne; simp at hne
        refine X86WP.Loop.nil_exit (l := "whnf_core_ua__peel_l") (X86WP.Loop.label_head hbm rfl) ?_
        have hφ4 := ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.fuel_pos4 hf4 hφ64
        xcut (.pl σ x (φ - 4) v wsF body 1)
        · exact ⟨hPl _ rfl hbp h14 h15 (by first | rfl | exact hdf) Kept.intro hdi1 rfl h13 h12 hbx hφ4, by omega, ty2, body2, hbv⟩
        · simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.MemB]
          rw [hws']
          refine sat_sepExists.2 ⟨l, sat_pure_sepConj.2 ⟨⟨h16, h24, h32⟩, ?_⟩⟩
          simp only [ConLecheX86.Prove.F7.WhnfCore.Fr, LocCells, Buf, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell,
            TowerCell]
          rw [← hbp]
          simp only [hS', hB']
          rw [ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.fuel_sub4 hφ4 hφ64] at hm
          xsep hm
        · first | omega | (simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.cuts]; omega)

end ConLecheX86.F2.Prove.F7.WhnfCore
