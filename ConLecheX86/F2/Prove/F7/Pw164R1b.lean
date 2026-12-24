import ConLecheX86.F2.Prove.F7.Pw164Base
import ConLecheX86.F2.Prove.F7.Pw164Facts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.Pw164R1b
import X86WP.Heap.Store

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.F7.PropPw

namespace ConLecheX86.F2.Prove.F7.Pw164

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Pw164
open_if_ns ConLecheX86.F2.Prove.F7

variable [XHost] (W : KView)

set_option maxHeartbeats 2000000

/-- **ENV's words**: one word list at `e.eb`, the decoded prefix below `e.et ≤ |ews|`. -/
theorem envWords {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg}
    (hr : ConLecheX86.F2.Prove.Env.EnvRep st V img e) (ha : EnvAcc e) :
    e.et ≤ e.ews.length ∧ WrOK e.eb (8 * e.ews.length) ∧ e.eb.toNat + 8 * e.ews.length ≤ 2 ^ 64 ∧
      ∀ S, EnvCells S e ⊢ (e.eb ↦₆₄* e.ews) ∗ anyHeap :=
  ⟨hr.et_le, ha.1, hr.eb_geom.2, fun _ => by
    unfold EnvCells
    repeat (first | exact anyHere | exact anyLast | apply anySkip)⟩

/-- ENV's word list out of a memory assertion that holds the environment's cells. -/
theorem envWordsAt {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {S : BitVec 64} {P F : SepProp}
    (hP : P ⊢ EnvCells S e ∗ F) (hr : ConLecheX86.F2.Prove.Env.EnvRep st V img e) (ha : EnvAcc e) :
    P ⊢ (e.eb ↦₆₄* e.ews) ∗ anyHeap :=
  anyChain (SepProp.entails_trans hP anyHere) ((envWords hr ha).2.2.2 S)

/-! ## The region -/

/-- **`prop_pw__proj`**: the head is `proj S i y`; `env_find_table S` answers the table, `i` is tested against
`numFields` and the body goes to `prop_pw__tsp` in the proj mode. -/
theorem r_projE {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code k)
    (heft : ConLecheX86.F2.Prove.Env.envFindTableC.Meets 0 (Kraken.Labels.label! "env_find_table"))
    (nd : Nat) (hnd : 256 ≤ nd)
    (x : KArgs (KView.withEnv W) HE)
    (R : SepProp) (ra : Int64) (t : MachineData) (h S y : Handle) (i : Nat) (φc : Nat) :
    (cuts W nd x t R ra).Region ((propPwC W nd).Outcome 0 x R ra t) (.projE h S y i φc) := by
  xenter hk
  obtain ⟨hhot, hdi, hh32, hv, hinv⟩ := hpre
  obtain ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩ := hhot
  have hhot : Hot W nd x t φc s :=
    ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩
  obtain ⟨-, hfl, -, hspan8, -⟩ := live_facts2 hrep.1 hv
  obtain ⟨hSlt, hylt, hnmS⟩ := proj_kids hrep.1.wf hv
  have hS32 : S < 2 ^ 32 := by simp only [handle_eq] at hSlt hh32 ⊢; lia
  have hy32 : y < 2 ^ 32 := by simp only [handle_eq] at hylt hh32 ⊢; lia
  have hspan4 : h + 8 ≤ x.x.img.us.length := by
    simpa [Node.units, Node.small, Node.words] using hspan8
  have hi64 : i < 2 ^ 64 := by
    have hf := node_fits' hrep.1.wf hv
    simpa [Node.fits] using hf
  have hB' : x.B = s.regs.r15.toBitVec := by rw [hsaved.2.2.2.2.2, h15]
  have hS' : x.S = s.regs.r14.toBitVec := by rw [hsaved.2.2.2.2.1, h14]
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by
    rw [← hB']; exact hacc.1.2.1
  have hBw : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [← hB']; exact hacc.1.2.1
  have hdiS : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = S :=
    ldPkLoU hdi hfl.1 hS32 hy32
  have hwi : u64At x.x.img.us (s.regs.rdi.toBitVec.toNat + 6) = BitVec.ofNat 64 i := by
    rw [hdi]; exact hfl.2
  have hsprsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have h8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by rw [hsprsp]; lia
  have h16 : x.lo.toNat + 16 ≤ s.regs.rsp.toBitVec.toNat := by rw [hsprsp]; lia
  have halt : s.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [hsprsp]; exact hal
  have hareas : StackArea x.lo s.regs.rsp.toBitVec := by rw [hsprsp]; exact harea
  obtain ⟨hsr, hsw⟩ := hareas.guard (slack := 8) (by lia)
  have hr8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hareac : StackArea x.lo (s.regs.rsp.toBitVec - 8#64 - 8#64) := by
    have hb := hareas.below (n := 16) h16
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 8#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hb
  have halc : (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0 := by rw [hr8]; lia
  have hlo8 : x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 8#64).toNat := by rw [hr8]; lia
  simp only [handle_eq] at hdi hh32 hspan4 hdiS
  simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  simp only [hS', hB']
  rw [← hsp, peel8 h8]
  xrun hk
  refine ConLecheX86.F2.Prove.F7.wpS_callEnvFindTable W (F := ?F) (by xtgt) heft x x.x x.σ φc emp S ?hmem ?h14a ?h15a ?hrdia
    hnmS hrep hacc hareac hlo8 halc ?hdfa ?hreta
  case hmem =>
    simp only [KAt, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    simp only [hS', hB']
    xent
  case h14a => exact hS'.symm
  case h15a => exact hB'.symm
  case hrdia => exact hdiS
  case hdfa => first | rfl | exact hdf
  case hreta =>
  intro s1 hans
  simp only [KAt, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
  simp only [hS', hB']
  unfold TableAns at hans
  simp only [afterCall] at hans
  xrun hk
  ·
    have hz : s1.regs.rax.toBitVec = 0#64 := by assumption
    have hft : x.fe.findTableV x.σ.store S = none := by
      rcases hf : x.fe.findTableV x.σ.store S with _ | tb
      · rfl
      · simp only [hf] at hans
        exact absurd hz (ConLecheX86.F2.Prove.Env.TableAt.rax_ne_zero hrep.2.2.1.1 hans.1)
    xcut (.ret0 φc)
    · exact ⟨⟨hsp, by first | rfl | exact hdf, by first | exact hkept | assumption,
        by first | exact hsaved | assumption, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩,
        hinv.trans ((bind_run (hp_proj_none hv hft)).trans tailP_none)⟩
    · simp only [HotMem, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, emp_sepConj]
      simp only [hS', hB']
      rw [← hsp, peel8 h8]
      xsep hm
    · simp only [ph]; lia
  ·
    have hne : (s1.regs.rax.toBitVec == 0#64) = false := by assumption
    obtain ⟨tb, hft⟩ : ∃ tb, x.fe.findTableV x.σ.store S = some tb := by
      rcases hf : x.fe.findTableV x.σ.store S with _ | tb
      · simp only [hf] at hans
        rw [hans.1] at hne
        exact absurd hne (by decide)
      · exact ⟨tb, rfl⟩
    simp only [hft] at hans
    obtain ⟨htab, -⟩ := hans
    obtain ⟨o, p, c, hrcx, hrdx, hrax, hcrec, hname, hkind, hc5, hp0, hpw, htb⟩ := htab
    obtain ⟨hetle, hwE, hgE, -⟩ := envWords hrep.2.2.1.1 hacc.2.2.1
    have hEb0 : 0 < x.x.env.eb.toNat := hrep.2.2.1.1.eb_geom.1
    have hraxp : s1.regs.rax.toBitVec = x.x.env.eb + BitVec.ofNat 64 (8 * p) := hrax
    have hwE' : WrOK x.x.env.eb (8 * x.x.env.ews.length) := hwE
    have htw : 2 ≤ tableWords tb.numFields := by unfold tableWords; lia
    rw [show (KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env
        = EnvCells s.regs.r14.toBitVec x.x.env from rfl]
    have hanf : RdOK (s1.regs.rax.toBitVec + BitVec.ofNat 64 4) 4 :=
      rdokFld hwE' hraxp (by lia) (by lia)
    refine wpSRd (rdFld (j := 0) (b := 4) (c := 4) (w := .W32)
      (envWordsAt (S := s.regs.r14.toBitVec) (by xent) hrep.2.2.1.1 hacc.2.2.1) hraxp rfl
      (by decide) (by lia)) (fun hrc => ?_)
    have hnfeq : ConLecheX86.Prove.Store.fld (x.x.env.ews.getD p 0#64) 32 32 = tb.numFields := by rw [← htb]; rfl
    have hnf32 : tb.numFields < 2 ^ 32 := by rw [← hnfeq]; exact fld_lt _ _ _
    have hrcxn : (BitVec.setWidth 64 (BitVec.ofNat 32
        (ConLecheX86.Prove.Store.fld (x.x.env.ews.getD p 0#64) 32 32))).toNat = tb.numFields := by
      rw [hnfeq]; exact zxOfNat32 hnf32
    have hrdxn : (u64At x.x.img.us (s.regs.rdi.toBitVec.toNat + 6)).toNat = i := by
      rw [hwi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64]
    unfold tableWords at hpw htw
    xrun hk
    ·
      have hu : (u64At x.x.img.us (s.regs.rdi.toBitVec.toNat + 6)).ult
          (BitVec.setWidth 64 (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (x.x.env.ews.getD p 0#64) 32 32))) = false := by
        assumption
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, hrdxn, hrcxn] at hu
      xcut (.ret0 φc)
      · exact ⟨⟨hsp, by first | rfl | exact hdf, by first | exact hkept | assumption,
          by first | exact hsaved | assumption, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩,
          hinv.trans ((bind_run (hp_proj_ge hv hft (by lia))).trans tailP_none)⟩
      · simp only [HotMem, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, emp_sepConj]
        simp only [hS', hB']
        rw [show (KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env
            = EnvCells s.regs.r14.toBitVec x.x.env from rfl]
        rw [← hsp, peel8 h8]
        xsep hm
      · simp only [ph]; lia
    ·
      have hu : (u64At x.x.img.us (s.regs.rdi.toBitVec.toNat + 6)).ult
          (BitVec.setWidth 64 (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (x.x.env.ews.getD p 0#64) 32 32))) = true := by
        assumption
      simp only [BitVec.ult, decide_eq_true_eq, hrdxn, hrcxn] at hu
      have hlt : i < tb.numFields := hu
      have hbody : tb.bodies[i]? = some (u32At x.x.env.ews (p + 2) i) := by
        rw [← htb]
        exact bodies_at (by rw [htb]; exact hlt)
      have hb32 : u32At x.x.env.ews (p + 2) i < 2 ^ 32 := by
        simp only [u32At]; exact fld_lt _ _ _
      have hj : i < tb.bodies.size := by
        rw [← htb, bodies_size, htb]; exact hlt
      have hlive : LiveE x.σ.store (u32At x.x.env.ews (p + 2) i) := by
        have hlv := hrep.2.2.1.tbodies.live hft hj
        rwa [Array.getD_eq_getD_getElem?, hbody, Option.getD_some] at hlv
      have hoff16 : (u64At x.x.img.us (s.regs.rdi.toBitVec.toNat + 6)) * 4#64 + 16#64
          = BitVec.ofNat 64 (8 * (2 + i / 2) + 4 * (i % 2)) := by
        rw [hwi]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
        lia
      have harb : RdOK (s1.regs.rax.toBitVec + BitVec.ofNat 64 (8 * (2 + i / 2) + 4 * (i % 2))) 4 :=
        rdokFld hwE' hraxp (by lia) (by lia)
      rw [← hoff16, ← BitVec.add_assoc] at harb
      refine wpSRd (rdFld (j := 2 + i / 2) (b := 4 * (i % 2))
          (c := 8 * (2 + i / 2) + 4 * (i % 2)) (w := .W32)
          (envWordsAt (S := s.regs.r14.toBitVec) (by xent) hrep.2.2.1.1 hacc.2.2.1) hraxp rfl
          (by show 4 * (i % 2) + 4 ≤ 8; lia) (by lia)) (fun hrb => ?_)
      rw [← hoff16, ← BitVec.add_assoc] at hrb
      have hfldu : ConLecheX86.Prove.Store.fld (x.x.env.ews.getD (p + (2 + i / 2)) 0#64) (8 * (4 * (i % 2))) 32
          = u32At x.x.env.ews (p + 2) i := by
        simp only [u32At]
        rw [show p + (2 + i / 2) = p + 2 + i / 2 from by lia,
            show 8 * (4 * (i % 2)) = 32 * (i % 2) from by lia]
        rfl
      have hdib : (BitVec.setWidth 64 (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld
          (x.x.env.ews.getD (p + (2 + i / 2)) 0#64) (8 * (4 * (i % 2))) 32))).toNat
          = u32At x.x.env.ews (p + 2) i := (zxOfNat32 (fld_lt _ _ _)).trans hfldu
      xrun hk
      xcut (.tsp (u32At x.x.env.ews (p + 2) i) .proj φc)
      · exact ⟨⟨hsp, by first | rfl | exact hdf, by first | exact hkept | assumption,
          by first | exact hsaved | assumption, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩,
          hdib, hlive, by first | rfl | simp [OutOK],
          hinv.trans ((bind_congr (hp_proj hv hft hlt hbody)).trans (bind_assoc_run _ _ _))⟩
      · simp only [HotMem, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, emp_sepConj]
        simp only [hS', hB']
        rw [show (KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env
            = EnvCells s.regs.r14.toBitVec x.x.env from rfl]
        rw [← hsp, peel8 h8]
        xsep hm
      · simp only [ph, Handle] at hb32 ⊢; lia

end ConLecheX86.F2.Prove.F7.Pw164
