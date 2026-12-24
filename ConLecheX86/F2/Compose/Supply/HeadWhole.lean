import ConLecheX86.F2.Prove.Head.RawFKeep
import ConLecheX86.F2.Compose.Supply.RunSupplyAll
import ConLecheX86.F2.Prove.Head.LrHKeep
import ConLecheX86.F2.Prove.Head.RunClosed
import ConLecheX86.F2.Prove.Head.RunBase

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Model ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.View.WholeM (wholeKView wholeStk)
open ConLecheX86.F2.Prove.F7.InstLr (lrH)
open ConLecheX86.F2.Prove.Head
open ConLecheX86.F2.Compose.Bridge.RangeTabK (wmW)
open ConLecheX86.Prove.F11.ExtKeep.Knot (KnotKeepsX)

namespace ConLecheX86.F2.Compose.Supply.HeadWhole

/-- **The checker's knot only lets the store grow.** -/
theorem knotKeeps_text (L2 : Lim2) (fe : EnvV) (n : Nat) (e : Bool) : KnotKeepsX (KnotWc.Km L2 fe n e) :=
  ConLecheX86.F2.Prove.F11.ExtKeep.Defeq.knotKeepsX_headBodies L2 wmF fe
    (fun _ _ hK => fnsKeepX_wmC (kExtKeep_lrH fe) kExtKeep_askRawM hK) (kExtKeep_lrH fe) rawKeepX_rawF n e

/-- The three routines' places in the file of the head machine. -/
theorem places {k : Nat} [XHost] (h : XInfixAt ConLecheX86.Text.Version26.fn.wm_run k) :
    (∃ k1, XInfixAt WmCode.code_wm_run k1) ∧ (∃ k2, XInfixAt WmCode.code_wm_core k2) ∧ ∃ k3, XInfixAt WmCode.code_wm_proj k3 := by
  rw [← WmCode.code_eq_text] at h
  have h4 := h.append_right.append_right.append_right.append_right
  exact ⟨⟨_, h4.append_left⟩, ⟨_, h4.append_right.append_left⟩, ⟨_, h4.append_right.append_right⟩⟩

/-- **`wm_run`, `wm_proj` and `wm_core` at the whole view**, given the knot below the rank `n + 1`. -/
theorem head_whole [XHost] [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata] (M : LMap) {Lb : Nat} (hM : M.Is Lb)
    (V : ConLecheX86.F2.Compose.Views) {n : Nat}
    (hb : KnotBelow (KView.withEnv (wholeKView M V.WL)) (KnotWc.Km V.L2) (n + 1)) :
    (∀ m nr, 0 < m → m ≤ n + 1 → (wmRunC V.L2 (wholeKView M V.WL) (KnotWc.Km V.L2) wmF nr n m).Meets 0 (Kraken.Labels.label! "wm_run")) ∧
    (∀ m np, m ≤ n → (wmProjC V.L2 (wholeKView M V.WL) (KnotWc.Km V.L2) wmF np n m).Meets 0 (Kraken.Labels.label! "wm_proj")) ∧
    (∀ m nc, m ≤ n → (wmCoreC V.L2 (wholeKView M V.WL) (KnotWc.Km V.L2) wmF nc n m).Meets 0 (Kraken.Labels.label! "wm_core")) ∧
    (∀ m nc, m ≤ n → (wmCore1C V.L2 (wholeKView M V.WL) (KnotWc.Km V.L2) wmF (wholeStk M V.WL) nc n m).Meets 0 (Kraken.Labels.label! "wm_core")) := by
  obtain ⟨_, p⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_wm_run
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩⟩ := places p
  have hK : ∀ fe e, KnotKeepsX (KnotWc.Km V.L2 fe n e) := fun fe e => knotKeeps_text V.L2 fe n e
  exact head_closed (hs := wholeStk M V.WL) (lr := lrH) (wm := wmW M V.WL) h1 h3 h2 (roomOK (wholeStk M V.WL)) (RunSupply.kvLaw_whole M V)
    (fun _ _ => runFns_text hK) (fun _ _ hpj => RunSupply.runCallees_whole M hM V hb hK hpj)
    (fun m _ => ⟨72, 72, 0, 72, RunSupply.pjCallees_whole M hM V hb m (nr := 0) (by unfold ConLecheX86.Prove.F7.cStackSlack; omega)⟩)
    (wm_run_base (W := wholeKView M V.WL) (wmW M V.WL) h1 (roomOK (wholeStk M V.WL)))

end ConLecheX86.F2.Compose.Supply.HeadWhole
