import ConLecheX86.F2.Prove.Head.RProjOpenSpine
import ConLecheX86.F2.Prove.Head.RPkAns

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE resH)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head.POpen

/-- A binder's node: its body. -/
theorem pi_words {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h d a : Nat} (hv : st.viewE? h = some (.forallE d a)) :
    h + 3 ≤ img.us.length ∧ img.us.getD (h + 2) 0#32 = BitVec.ofNat 32 a ∧ LiveE st a := by
  obtain ⟨-, hF, -, hend, -⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 hok hv
  have hF' : img.us.getD (h + 1) 0#32 = BitVec.ofNat 32 d ∧ img.us.getD (h + 2) 0#32 = BitVec.ofNat 32 a := hF
  refine ⟨by simpa [Node.units, Node.small, Node.words] using hend, hF'.2, ?_⟩
  have hd := ConLecheX86.Link.decodeE_isSome_of_view hok.wf hv
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
  rw [ConLecheX86.Link.decodeE_of_view hok.wf hv] at hE
  obtain ⟨ef, ea, -, ha, -⟩ := ConLecheX86.Link.opt2_eq_some.mp hE
  exact live_of_dec (by rw [ha])

/-- One binder off. -/
theorem peel_pi {st : Store} {h d a : Handle} {m : Nat} (hv : st.viewE? h = some (.forallE d a)) (hm : 1 ≤ m) : Red.peelPisS st m h = Red.peelPisS st (m - 1) a := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Red.peelPisS, hv]; rfl

/-- No binder. -/
theorem peel_other {st : Store} {h : Handle} {v : NodeE} {m : Nat} (hv : st.viewE? h = some v) (hn : ∀ d a, v ≠ .forallE d a) (hm : 1 ≤ m) :
    Red.peelPisS st m h = none := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Red.peelPisS, hv]
  cases v <;> first | rfl | exact absurd rfl (hn _ _)

section

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns} {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6400000 in
/-- **`wm_run__pt`.** -/
theorem r_pt {k0 : Nat} (hk : XInfixAt WmCode.code_wm_run k0)
    {post : MachineState → Prop} (hkp : StepKeeps L (runP K C n y)) (hf : StepFalls L (runP K C n y)) (S : Handle) (i : Nat) (x : Handle)
    {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M .disp g q₀) {n₀ : Nat} (hm : wmMeas g.σ.store g.φ .disp g.s ≤ n₀ + 1) (g' : G W) (z : Handle)
    (e : Nat) (acc : List Handle) (j r k : Nat) (ty : Handle) :
    (ocuts L K C wm n y R ra t b S i x g).Region ((cuts L hs K C wm n y R ra t b M).Tgt post n₀) (.pt g' z e acc j r k ty) := by
  xenter hk
  obtain ⟨ho, hdi, hsi, hdx, hr8, hax, hargs, hlz, hlt, hk1, hk32, hr1, hr32, hjr⟩ := hpre
  obtain ⟨h14, h15, hB, hS, hA, hA2, hacc⟩ := ho.regs h
  have hok := ho.fway.rep.1
  obtain ⟨-, -, -, hty, hty32⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts hok hlt
  obtain ⟨vt, hvt⟩ := Option.isSome_iff_exists.mp hlt
  have hdn : s.regs.rdx.toBitVec.toNat = ty := by rw [hdx, BitVec.toNat_ofNat]; omega
  have hdl : s.regs.rdx.toBitVec.toNat < g'.x.img.us.length := by rw [hdn]; exact hty
  have hwc : g'.w.c = BitVec.ofNat 64 g'.s.c := (ho.hw.c (by simp)).elim id (fun e => absurd e.1 (by simp [Lab.looseC]))
  obtain ⟨hc1, hc2, hc3⟩ := cnt_sub hwc ho.c
  have hlv : LiveE g'.σ.store g'.s.t := by obtain ⟨_, hv⟩ := ho.view; rw [LiveE, hv]; rfl
  obtain rfl := ho.fway.rbp
  by_cases hpi : ∃ d a, vt = .forallE d a
  · obtain ⟨d, a, rfl⟩ := hpi
    obtain ⟨hcl, hw2, hla⟩ := pi_words hok hvt
    obtain ⟨-, -, -, -, ha32⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts hok hla
    have hdl3 : s.regs.rdx.toBitVec.toNat + 3 ≤ g'.x.img.us.length := by rw [hdn]; exact hcl
    simp only [Mem, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq, HwC] at hmem ⊢
    rw [← h15] at hmem ⊢
    xrun hk stops ["wm_run__hand"]
    case ht =>
      rename_i h1
      exact absurd rfl (ConLecheX86.F2.Prove.F7.ReduceProj.tag8_not hok.arena hvt (c := 7) (by decide) (by rw [← hdn]; exact h1))
    case ht =>
      rename_i h1 h2
      have hne : k ≠ 1 := by rintro rfl; rw [hr8] at h2; exact absurd h2 (by decide)
      xcut (.pt g' z e acc j r (k - 1) a)
      case pre =>
        refine ⟨ho.at' ?_ ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩, hdi, hsi, ?_, ?_, hax, hargs, hlz, hla, by omega, by omega, hr1, hr32, hjr⟩
        · dsimp only; rw [peel_pi hvt hk1]
        · show BitVec.setWidth 64 (g'.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 2) 0#32) = BitVec.ofNat 64 a
          rw [hdn, hw2]; exact zx ha32
        · show s.regs.r8.toBitVec - 1#64 = BitVec.ofNat 64 (k - 1)
          rw [hr8]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      case mem => simp only [Mem, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq, HwC]; rw [← h15]; exact hm
      case meas => omega
    case ht =>
      rename_i h1 h2 h3
      have hm0 : k = 1 := by
        have := congrArg BitVec.toNat h2
        rw [hr8, BitVec.toNat_ofNat] at this; simp only [BitVec.toNat_ofNat] at this; omega
      subst hm0
      have hc0 : g'.s.c ≠ 0 := fun e => by rw [hc1.2 e] at h3; exact absurd h3 (by decide)
      have hjl : j < acc.length := by omega
      have hpl : (Red.peelPisS g'.σ.store 1 ty).isSome := by rw [peel_pi hvt (Nat.le_refl _)]; rfl
      xcut (.pa ⟨{ g'.s with c := g'.s.c - 1 }, g'.σ, g'.x, g'.φ, { g'.w with c := g'.w.c - 1#64 }⟩ e (acc[j]'hjl) z r acc)
      case pre =>
        refine ⟨?_, hdi, hsi, hax, hr1, hr32, hlz, hargs, by omega, ?_⟩
        · exact
            { fway := ho.fway.next (s' := { g'.s with c := g'.s.c - 1 }) (w' := { g'.w with c := g'.w.c - 1#64 }) (by
                dsimp only
                rw [ite_eq_left hpl, ite_eq_right hc0, List.getElem?_eq_getElem hjl]) ⟨rfl, rfl, ho.fway.df, rfl, rfl⟩
              rbx := ho.rbx, r13 := ho.r13, r12 := ho.r12, view := ho.view
              hw := { ho.hw.to (l' := .disp) (s' := g'.s) (by simp) (by simp [Lab.looseC]) (by simp) (by simp) ⟨rfl, rfl, rfl, rfl, rfl⟩ with
                c := fun _ => .inl (hc3 hc0) }
              wf := ho.wf, c := Nat.le_trans (Nat.sub_le _ _) ho.c, env := ho.env, note := ho.note }
        · rw [show acc.length - r = j by omega]; exact List.getElem?_eq_getElem hjl
      case mem => simp only [Mem, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq, HwC]; rw [← h15]; xsep hm
      case meas => omega
    case pos.h.hf.h.h.hf.h.hf =>
      rename_i h1 h2 h3
      have hm0 : k = 1 := by
        have := congrArg BitVec.toNat h2
        rw [hr8, BitVec.toNat_ofNat] at this; simp only [BitVec.toNat_ofNat] at this; omega
      subst hm0
      have hc0 : g'.s.c = 0 := hc1.1 h3
      have hpl : (Red.peelPisS g'.σ.store 1 ty).isSome := by rw [peel_pi hvt (Nat.le_refl _)]; rfl
      refine exit_in (exit_lab hkp hf h hm .hand rfl (fun m hm' => ⟨⟨g'.s, g'.σ, g'.x, g'.φ, { g'.w with c := g'.w.c - 1#64 }⟩, ?_, ?_⟩))
      · refine ho.fway.did (s' := g'.s) (w' := { g'.w with c := g'.w.c - 1#64 }) ?_ hlv rfl rfl ho.fway.df rfl rfl ⟨ho.rbx, ho.r13, ho.r12, trivial⟩
          { ho.hw.to (l' := .hand) (s' := g'.s) (by simp) (by simp [Lab.looseC]) (by simp) (by simp) ⟨rfl, rfl, rfl, rfl, rfl⟩ with
            c := fun _ => .inr ⟨trivial, hc0, hc2 hc0⟩ } (ho.note.mono (Nat.zero_le _))
        dsimp only
        rw [ite_eq_left hpl, ite_eq_left hc0]; rfl
      · simp only [Mem, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq, HwC]; rw [← h15]; xsep hm'
  · simp only [Mem, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq, HwC] at hmem ⊢
    rw [← h15] at hmem ⊢
    xrun hk stops ["wm_run__hand"]
    case ht =>
      xcut (.pn g')
      case pre =>
        exact ho.at' (by dsimp only; rw [peel_other hvt (fun d a e => hpi ⟨d, a, e⟩) hk1]; rfl) ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
      case mem => simp only [Mem, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq, HwC]; rw [← h15]; exact hm
      case meas => omega
    case neg.h.hf =>
      rename_i h1
      have ht := ConLecheX86.F2.Prove.F7.ReduceProj.tag8_is hok.arena hvt (c := 7) (by decide) (by rw [← hdn]; exact h1)
      exfalso
      cases vt <;> first | exact hpi ⟨_, _, rfl⟩ | (simp [tagOf] at ht)

end

end ConLecheX86.F2.Prove.Head.POpen
