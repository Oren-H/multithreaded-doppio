import ConLecheX86.F2.Prove.Head.RProjOpenPv
import ConLecheX86.F2.Prove.F5.Spine2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE resH)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head.POpen

/-- An application's node: its two units, its function below it and live, its argument live. -/
theorem app_words {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h f a : Nat} (hv : st.viewE? h = some (.app f a)) :
    h + 3 ≤ img.us.length ∧ img.us.getD (h + 1) 0#32 = BitVec.ofNat 32 f ∧ img.us.getD (h + 2) 0#32 = BitVec.ofNat 32 a ∧ f < h ∧ a < h ∧ LiveE st f ∧
      LiveE st a ∧ h < 2 ^ 32 := by
  obtain ⟨-, hF, -, hend, h32⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 hok hv
  have hF' : img.us.getD (h + 1) 0#32 = BitVec.ofNat 32 f ∧ img.us.getD (h + 2) 0#32 = BitVec.ofNat 32 a := hF
  obtain ⟨k2, k3, k1, k4⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hv
  exact ⟨by simpa [Node.units, Node.small, Node.words] using hend, hF'.1, hF'.2, k2, k3, k1, k4, h32⟩

/-- A 32-bit move of a handle. -/
theorem zz {r : BitVec 64} {v : Nat} (h : r = BitVec.ofNat 64 v) (hv : v < 2 ^ 32) : BitVec.setWidth 64 (BitVec.setWidth 32 r) = r := by
  subst h; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
  {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)}

set_option maxHeartbeats 3200000 in
theorem r_pe {k0 : Nat} (hk : XInfixAt WmCode.code_wm_run k0) {post : MachineState → Prop} (S : Handle) (i : Nat) (x : Handle)
    {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M .disp g q₀) (g' : G W) (z : Handle) (e : Nat) :
    (ocuts L K C wm n y R ra t b S i x g).Region post (.pe g' z e) := by
  xenter hk
  obtain ⟨ho, hdi, hsi, hlz⟩ := hpre
  obtain ⟨h14, h15, hB, hS, hA, hA2, hacc⟩ := ho.regs h
  have hok := ho.fway.rep.1
  obtain ⟨vz, hvz⟩ := Option.isSome_iff_exists.mp hlz
  obtain ⟨-, hz3, -, hzl, hz32⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts hok hlz
  have hdn : s.regs.rdi.toBitVec.toNat = z := by rw [hdi, BitVec.toNat_ofNat]; omega
  have hdd : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = z := by rw [zz hdi hz32]; exact hdn
  obtain rfl := ho.fway.rbp
  simp only [Mem, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq, HwC] at hmem ⊢
  rw [← h15] at hmem ⊢
  xrun hk
  case ht =>
    rename_i h1
    have ht := ConLecheX86.F2.Prove.F7.ReduceProj.tag8_not hok.arena hvz (c := 5) (by decide) (by rw [← hdd]; exact h1)
    have hna : ∀ f a, vz ≠ .app f a := by rintro f a rfl; exact ht rfl
    xcut (.ph g' z e z [])
    · exact ⟨ho.at' rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩, hdi, hsi, hdd, rfl, ConLecheX86.F2.Prove.F5.Spine.appFnS_other hvz hna,
        ConLecheX86.F2.Prove.F5.Spine.appArgsAccS_other hvz hna _, hlz, hlz, by decide⟩
    · simp only [Mem, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq, HwC]
      rw [← h15]; exact hm
  · rename_i h1
    have ht := ConLecheX86.F2.Prove.F7.ReduceProj.tag8_is hok.arena hvz (c := 5) (by decide) (by rw [← hdd]; exact h1)
    obtain ⟨f, a, rfl⟩ := (ConLecheX86.F2.Prove.F5.Spine.tag_app_iff vz).mp ht
    xcut (.pw g' z e z [])
    · exact ⟨ho.at' rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩, hdi, hsi, hdd, rfl, rfl, rfl, hlz, by simp, f, a, hvz⟩
    · simp only [Mem, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq, HwC]
      rw [← h15]; exact hm
    · have : @LT.lt Nat _ z (2 ^ 32) := hz32
      omega

set_option maxHeartbeats 3200000 in
theorem r_pw {k0 : Nat} (hk : XInfixAt WmCode.code_wm_run k0) {post : MachineState → Prop} (S : Handle) (i : Nat) (x : Handle)
    {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M .disp g q₀) (g' : G W) (z : Handle) (e : Nat) (cur : Handle) (acc : List Handle) :
    (ocuts L K C wm n y R ra t b S i x g).Region post (.pw g' z e cur acc) := by
  xenter hk
  obtain ⟨ho, hdi, hsi, hdx, hcx, hfn, hargs, hlz, hbd, f, a, hv⟩ := hpre
  obtain ⟨h14, h15, hB, hS, hA, hA2, hacc⟩ := ho.regs h
  have hok := ho.fway.rep.1
  obtain ⟨-, -, -, -, hz32⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts hok hlz
  obtain ⟨hcl, hw1, hw2, hf, ha, hlf, hla, hcur32⟩ := app_words hok hv
  obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.mp hlf
  obtain ⟨-, hf3, -, hfl, hf32⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts hok hlf
  have hz32' : @LT.lt Nat _ z (2 ^ 32) := hz32
  have hc32' : @LT.lt Nat _ cur (2 ^ 32) := hcur32
  have hrd : BitVec.setWidth 64 (g'.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32) = BitVec.ofNat 64 f := by rw [hdx, hw1]; exact zx hf32
  have hrn : (BitVec.ofNat 64 f).toNat = f := by rw [BitVec.toNat_ofNat]; omega
  have hdl : s.regs.rdx.toBitVec.toNat + 3 ≤ g'.x.img.us.length := by rw [hdx]; exact hcl
  have hfl' : (BitVec.ofNat 64 f).toNat + 1 ≤ g'.x.img.us.length := by rw [hrn]; omega
  have hcnt : (s.regs.rcx.toBitVec + 1#64).toNat = (a :: acc).length := by
    rw [BitVec.toNat_add, hcx]; simp only [List.length_cons, BitVec.toNat_ofNat]; omega
  have hfn' := hfn.trans (ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf)
  have hargs' := hargs.trans (ConLecheX86.F2.Prove.F5.Spine.appArgsAccS_app (acc := acc) hv hf)
  have hbd' : (a :: acc).length + f ≤ z := by simp only [List.length_cons]; omega
  obtain rfl := ho.fway.rbp
  simp only [Mem, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq, HwC] at hmem ⊢
  rw [← h15] at hmem ⊢
  xstep
  rw [hrd]
  xrun hk
  · rename_i h1
    have ht := ConLecheX86.F2.Prove.F7.ReduceProj.tag8_is hok.arena hvf (c := 5) (by decide) (by rw [← hrn]; exact h1)
    obtain ⟨f', a', rfl⟩ := (ConLecheX86.F2.Prove.F5.Spine.tag_app_iff vf).mp ht
    xcut (.pw g' z e f (a :: acc))
    · exact ⟨ho.at' rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩, hdi, hsi, hrn, hcnt, hfn', hargs', hlz, hbd', f', a', hvf⟩
    · simp only [Mem, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq, HwC]
      rw [← h15]; exact hm
    · have : @LT.lt Nat _ f cur := hf
      omega
  · rename_i h1
    have ht := ConLecheX86.F2.Prove.F7.ReduceProj.tag8_not hok.arena hvf (c := 5) (by decide) (by rw [← hrn]; exact h1)
    have hna : ∀ f a, vf ≠ .app f a := by rintro f a rfl; exact ht rfl
    xcut (.ph g' z e f (a :: acc))
    · exact ⟨ho.at' rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩, hdi, hsi, hrn, hcnt, hfn'.trans (ConLecheX86.F2.Prove.F5.Spine.appFnS_other hvf hna),
        hargs'.trans (ConLecheX86.F2.Prove.F5.Spine.appArgsAccS_other hvf hna _), hlz, hlf, by omega⟩
    · simp only [Mem, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq, HwC]
      rw [← h15]; exact hm
    · omega

end ConLecheX86.F2.Prove.Head.POpen
