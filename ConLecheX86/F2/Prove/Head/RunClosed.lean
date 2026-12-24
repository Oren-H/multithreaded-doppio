import ConLecheX86.F2.Prove.Head.Regs
import ConLecheX86.F2.Prove.Head.RunC
import ConLecheX86.F2.Prove.Head.CoreR
import ConLecheX86.F2.Prove.Head.Proj

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (cStackSlack)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

open ConLecheX86.F2.Prove.Head.WmCode (code_wm_run code_wm_core code_wm_proj)

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
  {lr : EnvV → Handle → Handle → Array Handle → RM Handle} {wm : WMem (KView.withEnv W)}

/-- **The three together**, by induction on the bound of `S_FUEL`; `wm_core` at both its starts. -/
theorem head_closed {kr kp kc : Nat} (hkr : XInfixAt code_wm_run kr) (hkp : XInfixAt code_wm_proj kp) (hkc : XInfixAt code_wm_core kc) {n : Nat}
    (hroom : RoomOK hs C) (hKv : Pj.KvLaw W) (F : ∀ m, m ≤ n → RunFns L (W := W) K C lr n m)
    (H : ∀ m, m ≤ n → (wmProjC L W K C 0 n m).Meets 0 (Kraken.Labels.label! "wm_proj") → RunCallees L hs K C lr wm n m)
    (P : ∀ m, m ≤ n → ∃ ng npu npl ns, PjCallees L W K C ng npu npl ns 0 n m)
    (hbase : (wmRunC L W K C 0 n 0).Meets 0 (Kraken.Labels.label! "wm_run")) :
    (∀ m nr, 0 < m → m ≤ n + 1 → (wmRunC L W K C nr n m).Meets 0 (Kraken.Labels.label! "wm_run")) ∧
    (∀ m np, m ≤ n → (wmProjC L W K C np n m).Meets 0 (Kraken.Labels.label! "wm_proj")) ∧
    (∀ m nc, m ≤ n → (wmCoreC L W K C nc n m).Meets 0 (Kraken.Labels.label! "wm_core")) ∧
    (∀ m nc, m ≤ n → (wmCore1C L W K C hs nc n m).Meets 0 (Kraken.Labels.label! "wm_core")) := by
  have hproj : ∀ m, m ≤ n → (wmRunC L W K C 0 n m).Meets 0 (Kraken.Labels.label! "wm_run") → ∀ np,
      (wmProjC L W K C np n m).Meets 0 (Kraken.Labels.label! "wm_proj") := fun m hm hr np => by
    obtain ⟨ng, npu, npl, ns, h⟩ := P m hm
    exact wm_proj_meets L W K C hkp hm hKv h hr np
  have hregs : ∀ m, m ≤ n → (wmRunC L W K C 0 n m).Meets 0 (Kraken.Labels.label! "wm_run") → Regions L hs K C wm n m := fun m hm hr =>
    regions hkr (F m hm) (H m hm (hproj m hm hr 0))
  have hrun : ∀ m, m ≤ n + 1 → (wmRunC L W K C 0 n m).Meets 0 (Kraken.Labels.label! "wm_run") := by
    intro m
    induction m with
    | zero => exact fun _ => hbase
    | succ m ih => exact fun hm => wm_run_meets hkr (by omega) (hregs m (by omega) (ih (by omega))) hroom 0
  refine ⟨fun m nr h0 hm => ?_, fun m np hm => hproj m hm (hrun m (by omega)) np, fun m nc hm => ?_, fun m nc hm => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact wm_run_meets hkr (by omega) (hregs m (by omega) (hrun m (by omega))) hroom nr
  · exact wm_core_meets hkc hkr hm (fun m' h' => hregs m' (by omega) (hrun m' (by omega))) hroom nc
  · exact wm_core1_meets hkc hkr hm (fun m' h' => hregs m' (by omega) (hrun m' (by omega))) hroom nc

end ConLecheX86.F2.Prove.Head
