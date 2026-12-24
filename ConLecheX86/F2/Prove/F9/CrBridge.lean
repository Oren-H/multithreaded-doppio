import ConLecheX86.F2.Prove.F9.UcBridge
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc)
open ConLecheX86.Prove.Walk (aWords StampsLe)
open ConLecheX86.F2.Prove.F9.Uc.CrForm (CArgs TopCells HNames HWk crTopC crTopXE)
open ConLecheX86.Prove.F9.Resolve (EArg)
open ConLecheX86.F2.Prove.F9.Resolve (constsResolveDC)

namespace ConLecheX86.F2.Prove.F9.Uc
open_if_ns ConLecheX86.Prove.F9.Uc

variable [XHost] (T : ConLecheX86.F2.Prove.F11.TierI)

/-- The knot's cells are the cells form's plus the rest (`consts_resolve`'s `pre` is `unres_class`' `pre`, and
`crTopC.pre` is `ucTopC.pre`). -/
theorem pre_eq_cr (L : UcLink T.V) (nd : Nat) (a : KArgs T.V EArg) (t : MachineData) :
    (constsResolveDC T nd).pre a t = (crTopC.pre (cOf T L a) t ∗ restU T L a) :=
  pre_eq T L nd a t

theorem args_of_cr (L : UcLink T.V) {nd : Nat} (hnd : 32 ≤ nd) (a : KArgs T.V EArg) (t : MachineData)
    (h14 : t.regs.r14.toBitVec = a.S) (h15 : t.regs.r15.toBitVec = a.B)
    (hdi : t.regs.rdi.toBitVec.toNat = a.a.e) (hlive : LiveE a.σ.store a.a.e)
    (hrep : KRep T.V a.fe a.x a.σ) (hφ : a.φ ≤ fuelTop)
    (hslack : a.lo.toNat + cStackSlack ≤ a.lim.toNat)
    (hneed : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat) (hres : ConLecheX86.Prove.View.RBase a.σ.store a.fe) :
    crTopC.args (cOf T L a) t := by
  obtain ⟨him, -, henv, hh, hkept⟩ := hrep
  obtain ⟨hn, hw, -⟩ := L.hnames a.fe a.x.img a.x.kept a.σ a.x.hs hkept hh
  obtain ⟨hlen, hstp, hroom⟩ := L.memo a.fe a.x.img a.x.kept a.σ hkept
  refine ⟨h14, h15, hdi, him, L.env.ok a.fe a.σ.store a.x.img a.x.env henv, ?_, hn, hw,
    hlen, hstp, ?_, ?_, hroom, ?_, hres⟩
  · obtain ⟨w, hw'⟩ := Option.isSome_iff_exists.1 hlive
    exact ⟨w, ConLecheX86.Link.node?_of_viewE hw'⟩
  · show a.lo.toNat + 64 ≤ a.lim.toNat
    simp only [cStackSlack] at hslack; lia
  · show a.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat
    lia
  · show a.φ < 2 ^ 64
    simp only [fuelTop] at hφ; lia

/-- **`consts_resolve`'s post, re-packed.** The generation, the memo and the fuel word the cells form left become
the knot's new image (`cPut`); the answer `b` is the cells form's, the model state the one at the call. -/
theorem post_cr (L : UcLink T.V) (nd : Nat) (a : KArgs T.V EArg) (t s : MachineData) (b : Bool)
    (hcr : @ConLecheX86.Model.Ind.constsResolveFFastF2 RState T.I a.fe a.a.e a.σ = .ok (b, a.σ))
    (hrax : s.regs.rax.toBitVec = if b then 1#64 else 0#64)
    (hrep : KRep T.V a.fe a.x a.σ) :
    (crTopC.post (cOf T L a) t s ∗ restU T L a) ⊢ (constsResolveDC T nd).post a t s := by
  have hw := (L.memo a.fe a.x.img a.x.kept a.σ hrep.2.2.2.2).1
  intro hp hh
  simp only [crTopC, ConLecheX86.F2.Prove.F9.Cr.crTopC, sepExists_sepConj_left] at hh
  obtain ⟨g, w, f, hh⟩ := hh
  dsimp only at hh
  rw [sepConj_assoc (⌜_⌝), pure_sepConj] at hh
  obtain ⟨⟨hlen, hstp, hf⟩, hh⟩ := hh
  rw [← cells_eq T L a g w f t.regs.rsp.toBitVec] at hh
  simp only [constsResolveDC, ConLecheX86.F2.Prove.F7.rmC]
  refine ⟨b, a.σ, cPut T L a g w, f, ?_⟩
  dsimp only
  rw [pure_sepConj]
  refine ⟨⟨hcr, ?_, ?_, ?_, Store.Ext.refl _, hf, ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _⟩, hh⟩
  · show s.regs.rax.toBitVec.toNat = b.toNat
    rw [hrax]; cases b <;> rfl
  · exact ⟨hrep.1, hrep.2.1, hrep.2.2.1, hrep.2.2.2.1,
      L.put_ok a.fe a.x.img a.x.kept a.σ g w hrep.2.2.2.2 hlen hstp⟩
  · exact ⟨⟨rfl, Nat.le_refl _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, T.V.tGeom_refl _, rfl, rfl,
      L.put_geom a.x.kept g w hlen hw⟩

/-- The X form gives the plain one: its end is the plain end with `a = cl_exhausted` added. -/
theorem crTopC_of_crTopXE {e : Int64} (h : crTopXE.Meets 0 e) : crTopC.Meets 0 e := by
  intro x R ra t hcall hargs hacc hstk
  refine h.use (x := x) (R := R) hcall hargs hacc hstk ?_
  intro st hout
  apply Eventually.done
  rcases hout with hr | ⟨hend, hmem⟩
  · exact Or.inl hr
  · exact Or.inr ⟨hend.1, hmem⟩

/-- **`consts_resolve` in the knot form, from `crTopC`.** -/
theorem constsResolveDC_of_crTopC {nd : Nat} (L : UcLink T.V) (hnd : 32 ≤ nd)
    (hrun : ∀ (fe : EnvV) (x : KImg T.V) (σ : RState) (h : Handle) (b : Bool),
      KRep T.V fe x σ → LiveE σ.store h →
      constsResolveH σ.store fe (natLitH σ.store fe fe.wk) (litFlagsH σ.store fe fe.wk) h = some b →
      @ConLecheX86.Model.Ind.constsResolveFFastF2 RState T.I fe h σ = .ok (b, σ))
    (hres : ∀ (fe : EnvV) (x : KImg T.V) (σ : RState), KRep T.V fe x σ → ConLecheX86.Prove.View.RBase σ.store fe)
    (hC : crTopC.Meets 0 (Kraken.Labels.label! "consts_resolve")) :
    (constsResolveDC T nd).Meets 0 (Kraken.Labels.label! "consts_resolve") := by
  intro a R ra t hcall hargs hacc hstk
  obtain ⟨h14, h15, ⟨hdi, hlive⟩, hrep, hφ, -, hslack, hneed⟩ := hargs
  obtain ⟨hka, -, harea⟩ := hacc
  obtain ⟨hal, hdf, hm⟩ := hcall
  have hargs' : crTopC.args (cOf T L a) t.noMem :=
    args_of_cr T L hnd a t.noMem h14 h15 hdi hlive hrep hφ hslack hneed (hres a.fe a.x a.σ hrep)
  have hacc' : crTopC.acc (cOf T L a) t.noMem :=
    acc_of T L a t.noMem hka harea (L.memo a.fe a.x.img a.x.kept a.σ hrep.2.2.2.2).1
  have e1 : (constsResolveDC T nd).pre a t.noMem ∗ R ⊢
      crTopC.pre (cOf T L a) t.noMem ∗ (restU T L a ∗ R) := by
    rw [← sepConj_assoc]
    exact sepConj_mono_left (by rw [pre_eq_cr T L nd a t.noMem]; exact entails_refl _)
  refine hC.use (x := cOf T L a) (R := restU T L a ∗ R)
    ⟨hal, hdf, Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono
      (fun _ h => h) (fun _ h => SepProp.Satisfies.mono e1 h) h) hm⟩ hargs' hacc' hstk ?_
  intro st hout
  apply Eventually.done
  rcases hout with ⟨hpc, hret, hkept, hres⟩ | ⟨hend, hmem⟩
  · left
    obtain ⟨b, hb, hrax⟩ := hres
    obtain ⟨h1, h2, h3, hmr⟩ := hret
    refine ⟨hpc, ⟨h1, h2, h3, ?_⟩, hkept, trivial⟩
    refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ hm' => Std.ExtHashMap.sep_mono
      (fun _ h => h) (fun _ hm2 => ?_) hm') hmr
    refine SepProp.Satisfies.mono ?_ hm2
    rw [← sepConj_assoc]
    exact sepConj_mono_left (post_cr T L nd a t.noMem st.data.noMem b
      (hrun a.fe a.x a.σ a.a.e b hrep hlive hb) hrax hrep)
  · right
    refine ⟨hend, ?_⟩
    refine SepProp.Satisfies.mono ?_ hmem
    rw [← sepConj_assoc]
    exact sepConj_mono_left (entails_anyHeap _)

/-- **`consts_resolve` in the knot form, from the X form** (the `crTopX`, this tree's `crTopXE`). -/
theorem constsResolveDC_of_crTopX {nd : Nat} (L : UcLink T.V) (hnd : 32 ≤ nd)
    (hrun : ∀ (fe : EnvV) (x : KImg T.V) (σ : RState) (h : Handle) (b : Bool),
      KRep T.V fe x σ → LiveE σ.store h →
      constsResolveH σ.store fe (natLitH σ.store fe fe.wk) (litFlagsH σ.store fe fe.wk) h = some b →
      @ConLecheX86.Model.Ind.constsResolveFFastF2 RState T.I fe h σ = .ok (b, σ))
    (hres : ∀ (fe : EnvV) (x : KImg T.V) (σ : RState), KRep T.V fe x σ → ConLecheX86.Prove.View.RBase σ.store fe)
    (hC : crTopXE.Meets 0 (Kraken.Labels.label! "consts_resolve")) :
    (constsResolveDC T nd).Meets 0 (Kraken.Labels.label! "consts_resolve") :=
  constsResolveDC_of_crTopC T L hnd hrun hres (crTopC_of_crTopXE hC)

end ConLecheX86.F2.Prove.F9.Uc
