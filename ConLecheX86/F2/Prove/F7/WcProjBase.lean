import ConLecheX86.F2.Prove.F7.WcProjAux

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.WhnfCore
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore

open ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : WcL)

def ProjGo : Prop :=
  ∀ {k0 : Nat} (hk : XInfixAt code k0) {N : Needs} (H : Hyp W K L N) (n : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K n) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (x : KImg (KView.withEnv W)) (φ mf : Nat) (P : List Handle) (cur : Handle)
    (hd : y.a.d < 2 ^ 64) (f : Nat) (s : MachineData) (l : Loc)
    (hC : Com W K n f y t σ x φ P (pk t P) (ML W K L f y (mf + 1) P cur) s)
    (hbx : s.regs.rbx.toBitVec.toNat = cur) (hφm : φ ≤ mf) (sn i pe : Nat)
    (hv : σ.store.viewE? cur = some (.proj sn i pe)) (hf : y.a.f = false)
    (σ1 : RState) (x1 : KImg (KView.withEnv W)) (φ1 : Nat)
    (hm1 : probeU y.fe y.e .whnfCore cur σ = .ok (none, σ1)) (hrep1 : KRep (KView.withEnv W) y.fe x1 σ1)
    (hgeo1 : KGeom (KView.withEnv W) x x1) (hext1 : σ.store.Ext σ1.store) (hφ1' : φ1 ≤ φ)
    (hext1_pk : ConLecheX86.F2.Prove.F7.KPadsKept σ.store σ1.store x.img x1.img),
    ExitS (fun a s' => Runs a s' ((cutsS W K L n y R ra t).Tgt ((whnfCoreC (KView.withEnv W) K n).Outcome 0 y R ra t)
        (fuelOf (Cut.proj σ x φ mf P cur) * 2 ^ 66 + rank (Cut.proj σ x φ mf P cur))))
      (Kraken.Labels.label! "whnf_core__proj_go") s
      (SepProp.Satisfies (Fr L.r ra t y.a.d y.a.f l P ∗ (KCells (KView.withEnv W) y.S y.B x1 ∗
        KnotWords y.S y.lim φ1 y.e ∗ memRegion y.lo ((pk t P).toNat - y.lo.toNat)) ∗ R))

end ConLecheX86.F2.Prove.F7.WhnfCore
