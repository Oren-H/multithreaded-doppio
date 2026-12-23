import ConLecheX86.F2.Prove.Head.WmIotaMajor

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F7.IotaB (IsName)

namespace ConLecheX86.F2.Prove.F7.WmIota

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7.IotaRec (rulesOff)

/-- `leaq (%rbp,%rsi,8), %rsi` behind the load of the rules' offset. -/
theorem rule_addr {base : BitVec 64} {q : Nat} (hq : q < 2 ^ 32) :
    base + BitVec.setWidth 64 (BitVec.ofNat 32 q) * 8#64 = base + BitVec.ofNat 64 (8 * (q + 2 * 0)) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, zx32 hq]
  simp only [BitVec.toNat_ofNat]
  omega

/-- The spine of a live node has a length, at least what is counted already. -/
theorem numArgs_total {st : Store} (hwf : st.WF) : ∀ (h n : Nat), LiveE st h → ∃ m, Red.numArgsS st h n = some m ∧ n ≤ m := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro n hl
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
    by_cases ha : ∃ f a, v = .app f a
    · obtain ⟨f, a, rfl⟩ := ha
      obtain ⟨hf, -, hfl, -⟩ := F5.Spine.app_kids hwf hv
      obtain ⟨m, hm, hle⟩ := ih f hf (n + 1) hfl
      exact ⟨m, by rw [F5.Spine.numArgsS_app hv hf]; exact hm, by omega⟩
    · exact ⟨n, F5.Spine.numArgsS_other hv (fun f a h => ha ⟨f, a, h⟩) n, Nat.le_refl _⟩

/-- What is counted on the way down a spine is below `2 ^ 32`. -/
theorem numArgs_bound {st : Store} (hwf : st.WF) {m h i : Nat} (hl : LiveE st h) (hna : Red.numArgsS st m 0 = Red.numArgsS st h i) (hm : m < 2 ^ 32) :
    i < 2 ^ 32 := by
  obtain ⟨q, hq, hle⟩ := numArgs_total hwf h i hl
  have := numArgs_le (hna.trans hq)
  omega

theorem meas_step {a h f : Nat} (hf : f < h) : a + f < a + h := by omega

theorem meas_pos {a b : Nat} (ha : 0 < a := by decide) : 0 < a + b := by omega

theorem meas_found {l : Nat} : 3 < 2 ^ 65 + l := by omega

theorem meas_hav {h : Nat} (hh : 0 < h) : 2 ^ 66 < 2 ^ 66 + h := by omega

theorem meas_rule {a l i h : Nat} (hl : l < 2 ^ 32) (ha : 2 ^ 66 ≤ a) : 2 ^ 65 + (l - i) < a + h := by omega

section Regions

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- The recursor's record in its area, at the call's environment. -/
theorem rec_area {n : Nat} {x : A W} {t : MachineData} (h0 : E0 W n x t) :
    ∃ (ws : List (BitVec 64)) (lim o : Nat), ConLecheX86.Prove.F7.IotaRec.RecArea x.x.env x.a.base ws lim ∧
      x.a.R = x.a.base + BitVec.ofNat 64 (8 * o) ∧ CRecOK ws lim o (.recInfo x.a.cv x.a.mI x.a.rP x.a.isK x.a.rules) ∧ lim ≤ ws.length ∧
      WrOK x.a.base (8 * ws.length) ∧ x.a.base.toNat + 8 * ws.length ≤ 2 ^ 64 ∧ ∀ S, EnvCells S x.x.env ⊢ (x.a.base ↦₆₄* ws) ∗ anyHeap := by
  obtain ⟨ws, lim, o, hra, hR, hcr⟩ := IotaRec.crecAt_area h0.hxi
  obtain ⟨h1, h2, h3, h4⟩ := IotaRecA.area_split hra h0.hrep.2.2.1.1 h0.hacc.2.2.1
  exact ⟨ws, lim, o, hra, hR, hcr, h1, h2, h3, h4⟩

set_option maxHeartbeats 16000000 in
/-- `wm_iota__v`: one argument a round; at the head, the constructor's name and the rule loop's start. -/
theorem r_v {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : A W) (R : SepProp) (ra : Int64) (t : MachineData) (g : G W) (i h : Nat) :
    (cuts W K n x R ra t).Region ((wmIotaC W K n).Outcome 0 x R ra t) (.v g i h) := by
  xenter hk
  obtain ⟨h0, hf, hg, hdx, hax, hlive, hna, hfn⟩ := hpre
  have hrep := hg.st.rep
  have hok := hrep.1
  have hacc := h0.hacc.of_geom hg.st.geo
  have hB15 : s.regs.r15.toBitVec = x.B := by rw [hf.h15]; exact h0.h15
  have hB : WrOK s.regs.r15.toBitVec (4 * g.x₁.img.us.length) := hB15 ▸ hacc.1.2.1
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hlive
  obtain ⟨htag, hfl1, hh1, hh2, hh32⟩ := F2.Prove.F5.Spine.live_facts hok hv
  have hrb : s.regs.rdx.toBitVec.toNat + 2 < g.x₁.img.us.length := by omega
  simp only [FMem, KCells, StoreCells2]
  rw [← hB15]
  have hg' : ∀ s' : MachineData, s'.regs.r13 = s.regs.r13 → s'.regs.r9 = s.regs.r9 → s'.regs.r8 = s.regs.r8 → GP W K n x g s' := fun s' a b c =>
    ⟨hg.peel, hg.run, hg.st, hg.live, (congrArg (fun r => r.toBitVec.toNat) a).trans hg.h13, by rw [b, c]; exact hg.crec, hg.head, hg.hind⟩
  xrun hk
  rotate_left
  ·
    rename_i hne
    rw [hdx] at hne
    have hnapp := not_app_of_tag hok hv hne
    have hfn' : Red.appFnS g.σ₁.store h = some h := F5.Spine.appFnS_other hv hnapp
    obtain ⟨h', hh1', hh2'⟩ := hg.head
    have hhh : h' = h := by rw [hfn, hfn'] at hh1'; exact (Option.some.inj hh1').symm
    subst hhh
    obtain ⟨hcj32, hcju⟩ := IotaRecA.viewE_const hok hh2'
    have hna' : Red.numArgsS g.σ₁.store g.major 0 = some i := hna.trans (F5.Spine.numArgsS_other hv hnapp i)
    xcut (.hav g)
    · refine ⟨h0, ⟨hf.hsp, hf.hdf, hf.hkept, hf.h14, hf.h15, hf.hbx, hf.hbp, hf.h12⟩, hg' _ rfl rfl rfl, ?_, ?_⟩
      · show (BitVec.setWidth 64 (g.x₁.img.us.getD (s.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat = g.cj
        rw [hdx, BitVec.toNat_setWidth, hcju]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hcj32 (by decide))
      · rw [hna']; exact congrArg some hax.symm
    · simp only [FMem, KCells, StoreCells2]
      rw [← hB15]
      xsep hm
    · exact meas_hav (Nat.lt_of_lt_of_le (by decide) hh1)
  ·
    rename_i h5
    rw [hdx] at h5
    obtain ⟨f, a, rfl⟩ := app_of_tag hok hv h5
    have hw1 := app_unit1 hok hv
    obtain ⟨hflt, -, hfl, -⟩ := F5.Spine.app_kids hok.wf hv
    xcut (.v g (i + 1) f)
    · refine ⟨h0, ⟨hf.hsp, hf.hdf, hf.hkept, hf.h14, hf.h15, hf.hbx, hf.hbp, hf.h12⟩, hg' _ rfl rfl rfl, ?_, ?_, hfl, ?_, ?_⟩
      · show (BitVec.setWidth 64 (g.x₁.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat = f
        rw [hdx, hw1]; exact unit_val' rfl (Nat.lt_trans hflt hh32)
      · show (s.regs.rax.toBitVec + 1#64).toNat = i + 1
        rw [BitVec.toNat_add, hax]; simp only [BitVec.toNat_ofNat]
        have hle : i < 2 ^ 32 := numArgs_bound hok.wf hlive hna (hg.live.lt32 hok.wf)
        omega
      · rw [hna, F5.Spine.numArgsS_app hv hflt]
      · rw [hfn, F5.Spine.appFnS_app hv hflt]
    · simp only [FMem, KCells, StoreCells2]
      rw [← hB15]
      xsep hm
    · exact meas_step hflt

end Regions

end ConLecheX86.F2.Prove.F7.WmIota
