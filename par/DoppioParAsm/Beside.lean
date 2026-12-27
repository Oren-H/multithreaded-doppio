import DoppioParAsm.Lift
import DoppioParAsm.Restrict

/-!
# The step of a worker beside the release's text

The new `rg_decl_kind` runs in a host where the release's own text and the new routines may be executed; every other routine
it reaches is the release's. `declKind_beside`, `declGate_beside`, `declStep_beside`: the contracts with the counter at the
wider host, from the release's contracts at the release's host `h`.
-/

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.F9.Decl
open ConLecheX86.Prove.F9.ArmX (withTbl)
open ConLecheX86.F2.Cap16.DrvFoldR (CurLaws)
open ConLecheX86.Prove.F9.Flush (FlushI)
open ConLecheX86.F2.Prove.F9.FlushR (flushCR MemoSplit StartStep RiseStep)
open ConLecheX86.F2.Prove.F9 ConLecheX86.F2.Prove.F9.Sg ConLecheX86.F2.Prove.F9.Sg.DeclGate
open ConLecheX86.Prove.F9.Pin (gH)
open ConLecheX86.Model.StrGate
open ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.F2.Prove.F9.PinsC ConLecheX86.F2.Prove.F9.PinsC.C16
open ConLecheX86.Prove.F9.ArmX (kindXC gateXC stepXC)
open ConLecheX86.Compose.Values.ArmsGeo (meets_of_map)
open ConLecheX86.F2.Compose.Values.ArmsGeo (restrictLoR)

namespace Doppio.Par

section
variable {h : XHost} {E : Std.Rco Int64 → Prop} {A : @ArmsIR h}
  {f : ByteArray → ByteArray → Except Exit (DS A.C × List DeclH)}

/-! ## The contracts that name the interface: they do not read the front -/

theorem kind_lift {tag : Option Nat} {d : Nat} {e : Int64}
    (H : @Contract.Meets _ h (@kindXC h (@ArmsIR.toIface h A) tag) d e) :
    @Contract.Meets _ (moreCode h E) (@kindXC (moreCode h E) (@ArmsIR.toIface (moreCode h E) (lift h E A f)) tag) d e := by
  letI : XHost := moreCode h E
  exact meets_of_map (c := @kindXC (moreCode h E) (@ArmsIR.toIface (moreCode h E) (lift h E A f)) tag)
    (c' := @kindXC h (@ArmsIR.toIface h A) tag)
    (fun x => ⟨x.S, x.B, x.d, x.σ, x.g, x.k, x.r, x.lo⟩) (fun _ _ => rfl) (fun _ _ _ _ _ hs => hs) (fun _ _ hx => hx)
    (fun _ _ hs => hs) (meets_moreCode h E H)

theorem arms_lift {d : Nat} (H : @Kind.ArmsX h (@ArmsIR.toIface h A) d) :
    @Kind.ArmsX (moreCode h E) (@ArmsIR.toIface (moreCode h E) (lift h E A f)) d :=
  @Kind.ArmsX.mk (moreCode h E) _ d (kind_lift H.thm) (kind_lift H.defn) (kind_lift H.ind) (kind_lift H.ax)
    (kind_lift H.opq) (kind_lift H.quot)

theorem basis_lift {d : Nat} {e : Int64} (H : @Contract.Meets _ h (@basisC (@ArmsIR.toIface h A) h) d e) :
    @Contract.Meets _ (moreCode h E) (@basisC (@ArmsIR.toIface (moreCode h E) (lift h E A f)) (moreCode h E)) d e := by
  letI : XHost := moreCode h E
  exact meets_of_map (c := @basisC (@ArmsIR.toIface (moreCode h E) (lift h E A f)) (moreCode h E))
    (c' := @basisC (@ArmsIR.toIface h A) h)
    (fun x => ⟨x.S, x.B, x.d, x.σ, x.g, x.k, x.r, x.lo⟩) (fun _ _ => rfl) (fun _ _ _ _ _ hs => hs) (fun _ _ hx => hx)
    (fun _ _ hs => hs) (meets_moreCode h E H)

theorem facts_lift {d : Nat} {e : Int64} (H : @Contract.Meets _ h (@factsC (@ArmsIR.toIface h A) h) d e) :
    @Contract.Meets _ (moreCode h E) (@factsC (@ArmsIR.toIface (moreCode h E) (lift h E A f)) (moreCode h E)) d e := by
  letI : XHost := moreCode h E
  exact meets_of_map (c := @factsC (@ArmsIR.toIface (moreCode h E) (lift h E A f)) (moreCode h E))
    (c' := @factsC (@ArmsIR.toIface h A) h)
    (fun x => ⟨x.S, x.B, x.d, x.σ0, x.g0, x.σ, x.g, x.r, x.lo⟩) (fun _ _ => rfl) (fun _ _ _ _ _ hs => hs)
    (fun _ _ hx => hx) (fun _ _ hs => hs) (meets_moreCode h E H)

/-- The same behind a recorded declaration. -/
theorem factsRec_lift {rec : DeclH → AM A.C Unit} {hb : BasisStable (@ArmsIR.toIface h A) rec}
    {hb' : BasisStable (@ArmsIR.toIface (moreCode h E) (lift h E A f)) rec} {d : Nat} {e : Int64}
    (H : @Contract.Meets _ h (@factsC (recI (@ArmsIR.toIface h A) rec hb) h) d e) :
    @Contract.Meets _ (moreCode h E)
      (@factsC (recI (@ArmsIR.toIface (moreCode h E) (lift h E A f)) rec hb') (moreCode h E)) d e := by
  letI : XHost := moreCode h E
  exact meets_of_map (c := @factsC (recI (@ArmsIR.toIface (moreCode h E) (lift h E A f)) rec hb') (moreCode h E))
    (c' := @factsC (recI (@ArmsIR.toIface h A) rec hb) h)
    (fun x => ⟨x.S, x.B, x.d, x.σ0, x.g0, x.σ, x.g, x.r, x.lo⟩) (fun _ _ => rfl) (fun _ _ _ _ _ hs => hs)
    (fun _ _ hx => hx) (fun _ _ hs => hs) (meets_moreCode h E H)

/-! ## The chain -/

/-- **`rg_decl_kind` beside the release's text.** -/
theorem declKind_beside {hb : BasisStable (@ArmsIR.toIface (moreCode h E) (lift h E A f)) (@recA h A)} {k : Nat}
    (hk : @XInfixAt (moreCode h E) kindCode k) (ha : @Kind.ArmsX h (@ArmsIR.toIface h A) 0) (hfv : @AtDeclR h A)
    (hV : @RecView h A)
    (hI2 : @Contract.Meets _ h (@installCR h A 2) 0 (Kraken.Labels.label! "env_install_defn"))
    (hI3 : @Contract.Meets _ h (@installCR h A 3) 0 (Kraken.Labels.label! "env_install_thm"))
    (hI4 : @Contract.Meets _ h (@installCR h A 4) 0 (Kraken.Labels.label! "env_install_opaque")) :
    @Contract.Meets _ (moreCode h E)
      (@kindXC (moreCode h E) (cntI (@ArmsIR.toIface (moreCode h E) (lift h E A f)) (@recA h A) hb) none) 0
      (Kraken.Labels.label! "rg_decl_kind") :=
  @declKind_cnt (moreCode h E) (lift h E A f) hb k hk (arms_lift ha) (atDecl_lift hfv) (recView_lift hV)
    (install_lift hI2) (install_lift hI3) (install_lift hI4)

/-- **`rg_decl_gate` beside the release's text**, at a view with the pinned constants' places. -/
theorem declGate_beside {rec : DeclH → AM A.C Unit}
    {hb : BasisStable (@ArmsIR.toIface (moreCode h E) (lift h E A f)) rec} {T : Tables2} {k : Nat}
    (hk : @XInfixAt (moreCode h E) GateR.code k) (hP : @PinsCIR h A T) (hfv : @AtDeclR h A) (hGE : @DivModPin.GrowsExt h A)
    (hTop : @TopKeep h A) (hByte : @LitByteLaw h A) (hM : @GateModel h A)
    (hN16 : gN gH 16 = some stringName) (hN100 : gN gH 100 = some stringOfByteArrayName)
    (hS : @Contract.Meets _ h (@storesA h A) 0 (Kraken.Labels.label! "decl_stores_string"))
    (hC : @Contract.Meets _ h (@strCertPinA h A) 0 (Kraken.Labels.label! "str_cert_pin"))
    (hT : @Contract.Meets _ h (@envTestA h A strTableOk) 0 (Kraken.Labels.label! "str_table_ok"))
    (hF : @Contract.Meets _ h (@findA h A) 0 (Kraken.Labels.label! "env_find"))
    (hK : @Contract.Meets _ (moreCode h E)
      (@kindXC (moreCode h E) (cntI (@ArmsIR.toIface (moreCode h E) (lift h E A f)) rec hb) none) 0
      (Kraken.Labels.label! "rg_decl_kind")) :
    @Contract.Meets _ (moreCode h E)
      (@gateXC (moreCode h E) (cntI (@ArmsIR.toIface (moreCode h E) (lift h E A f)) rec hb)) 0
      (Kraken.Labels.label! "rg_decl_gate") :=
  @declGate_cnt (moreCode h E) (lift h E A f) rec hb T k hk (pins_lift hP) (atDecl_lift hfv)
    (growsExt_lift hGE) (topKeep_lift hTop) (litByte_lift hByte) (gateModel_lift hM) hN16 hN100 (stores_lift hS)
    (strCertPin_lift hC) hK (envTest_lift hT) (find_lift hF)

/-- `rg_decl_kind` at a restriction of the view. -/
theorem kindLift_restrict {rec : DeclH → AM A.C Unit}
    {hb : BasisStable (@ArmsIR.toIface (moreCode h E) (lift h E A f)) rec} (G1 : A.G → Prop)
    (h1 : ∀ σ g σ' g', A.Grows σ g σ' g' → G1 g → G1 g') {tg : Option Nat} {d : Nat} {e : Int64}
    (H : @Contract.Meets _ (moreCode h E)
      (@kindXC (moreCode h E) (cntI (@ArmsIR.toIface (moreCode h E) (lift h E A f)) rec hb) tg) d e) :
    @Contract.Meets _ (moreCode h E) (@kindXC (moreCode h E)
      (cntI (@ArmsIR.toIface (moreCode h E) (lift h E (@restrictLoR h A G1 h1) f)) rec hb) tg) d e :=
  @kind_restrict_cnt (moreCode h E) (lift h E A f) rec hb G1 h1 tg d e H

/-- `rg_decl_gate` at the view, from every restriction. -/
theorem gateLift_restrict {rec : DeclH → AM A.C Unit}
    {hb : BasisStable (@ArmsIR.toIface (moreCode h E) (lift h E A f)) rec} {ι : Type} (Gk : ι → A.G → Prop)
    (hk : ∀ i σ g σ' g', A.Grows σ g σ' g' → Gk i g → Gk i g') (hall : ∀ g, ∃ i, Gk i g) {d : Nat} {e : Int64}
    (H : ∀ i, @Contract.Meets _ (moreCode h E) (@gateXC (moreCode h E)
      (cntI (@ArmsIR.toIface (moreCode h E) (lift h E (@restrictLoR h A (Gk i) (hk i)) f)) rec hb)) d e) :
    @Contract.Meets _ (moreCode h E)
      (@gateXC (moreCode h E) (cntI (@ArmsIR.toIface (moreCode h E) (lift h E A f)) rec hb)) d e :=
  @gate_restrict_cnt (moreCode h E) (lift h E A f) rec hb ι Gk hk hall d e H

/-- **`rg_decl_step` beside the release's text.** -/
theorem declStep_beside {rec : DeclH → AM A.C Unit}
    {hb : BasisStable (@ArmsIR.toIface (moreCode h E) (lift h E A f)) rec} {hbA : BasisStable (@ArmsIR.toIface h A) rec}
    {k : Nat} (hk : @XInfixAt (moreCode h E) StepR.code k)
    (hgate : @Contract.Meets _ (moreCode h E)
      (@gateXC (moreCode h E) (cntI (@ArmsIR.toIface (moreCode h E) (lift h E A f)) rec hb)) 0
      (Kraken.Labels.label! "rg_decl_gate"))
    (hbasis : @Contract.Meets _ h (@basisC (@ArmsIR.toIface h A) h) 0 (Kraken.Labels.label! "basis_names_ok"))
    (hfacts : @Contract.Meets _ h (@factsC (@ArmsIR.toIface h A) h) 0 (Kraken.Labels.label! "env_facts_ok"))
    (hfactsR : @Contract.Meets _ h (@factsC (recI (@ArmsIR.toIface h A) rec hbA) h) 0
      (Kraken.Labels.label! "env_facts_ok")) :
    @Contract.Meets _ (moreCode h E)
      (@stepXC (moreCode h E) (cntI (@ArmsIR.toIface (moreCode h E) (lift h E A f)) rec hb)) 0
      (Kraken.Labels.label! "rg_decl_step") :=
  @declStep_cnt (moreCode h E) (@ArmsIR.toIface (moreCode h E) (lift h E A f)) rec hb k hk hgate
    (basis_lift hbasis) (facts_lift hfacts) (factsRec_lift hfactsR)

end

end Doppio.Par

#print axioms Doppio.Par.declKind_beside
#print axioms Doppio.Par.declGate_beside
#print axioms Doppio.Par.gateLift_restrict
#print axioms Doppio.Par.declStep_beside
