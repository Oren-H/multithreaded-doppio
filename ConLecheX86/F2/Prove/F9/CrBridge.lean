import ConLecheX86.F2.Prove.F9.CrBoth
import ConLecheX86.Hand.F2.Prove.F9.UcBridgeR
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc)
open ConLecheX86.F2.Prove.F9.Cr (crTopBoth)
open ConLecheX86.Prove.F9.Resolve (EArg)
open ConLecheX86.F2.Prove.F9.Resolve (constsResolveDC)

namespace ConLecheX86.F2.Prove.F9.Uc
open_if_ns ConLecheX86.Prove.F9.Uc

variable [XHost] (T : ConLecheX86.F2.Prove.F11.TierI)

theorem cells_eq_cr (L : CvLink T.V) (a : KArgs T.V EArg) (g : BitVec 32) (w : List (BitVec 64)) (c : NumSt) (h : NumOK c) (f : Nat) (rsp : BitVec 64) :
    (ConLecheX86.F2.Prove.F7.KCells T.V a.S a.B (gPut T L a g w c h) ∗ KnotWords a.S a.lim f a.e ∗ emp ∗ memRegion a.lo (rsp.toNat - a.lo.toNat))
      = ((ConLecheX86.F2.Prove.F9.Cr.TopCells (gOf T L a).toCArgs g w f rsp ∗ (NumCells a.S c ∗ ConLecheX86.F2.Prove.F9.Cr.Top.CellD a.S)) ∗ restV T L a) := by
  have h1 := cells_eqR T L a a.σ.store a.x.img g w c h f rsp
  exact h1

theorem pre_eq_cr (L : CvLink T.V) (nd : Nat) (a : KArgs T.V EArg) (t : MachineData) :
    (constsResolveDC T nd).pre a t = (crTopBoth.pre (gOf T L a) t ∗ restV T L a) := pre_eq_cvR T L nd a t

theorem post_cr (L : CvLink T.V) (nd : Nat) (a : KArgs T.V EArg) (t s : MachineData) (b : Bool)
    (hcr : @ConLecheX86.Model.Ind.constsResolveFFastF2 RState T.I a.fe a.a.e a.σ = .ok (b, a.σ))
    (hrax : s.regs.rax.toBitVec = if b then 1#64 else 0#64)
    (hrep : KRep T.V a.fe a.x a.σ) :
    (crTopBoth.post (gOf T L a) t s ∗ restV T L a) ⊢ (constsResolveDC T nd).post a t s := by
  have hw := (L.memo a.fe a.x.img a.x.kept a.σ hrep.2.2.2.2).1
  intro hp hh
  simp only [crTopBoth, sepExists_sepConj_left] at hh
  obtain ⟨⟨c, g, w⟩, f, hh⟩ := hh
  dsimp only at hh
  rw [sepConj_assoc (⌜_⌝), pure_sepConj] at hh
  obtain ⟨⟨⟨hc, hf⟩, hlen, hstp⟩, hh⟩ := hh
  have hh' := (Entails.of_eq (cells_eq_cr T L a g w c hc f t.regs.rsp.toBitVec).symm) hp hh
  simp only [constsResolveDC, ConLecheX86.F2.Prove.F7.rmC]
  refine ⟨b, a.σ, gPut T L a g w c hc, f, ?_⟩
  dsimp only
  rw [pure_sepConj]
  refine ⟨⟨hcr, ?_, ?_, ?_, Store.Ext.refl _, hf, ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _⟩, hh'⟩
  · show s.regs.rax.toBitVec.toNat = b.toNat
    rw [hrax]; cases b <;> rfl
  · exact ⟨hrep.1, hrep.2.1, hrep.2.2.1, hrep.2.2.2.1, L.putN_ok _ _ _ _ c hc (L.put_ok a.fe a.x.img a.x.kept a.σ g w hrep.2.2.2.2 hlen hstp)⟩
  · exact ⟨⟨rfl, Nat.le_refl _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, T.V.tGeom_refl _, rfl, rfl, L.putN_geom _ _ c hc (L.put_geom a.x.kept g w hlen hw)⟩

theorem constsResolveDC_of_both {e : Int64} {nd : Nat} (L : CvLink T.V) (hnd : 64 ≤ nd)
    (hrun : ∀ (fe : EnvV) (x : KImg T.V) (σ : RState) (h : Handle) (b : Bool),
      KRep T.V fe x σ → LiveE σ.store h →
      constsResolveH σ.store fe (natLitH σ.store fe fe.wk) (litFlagsH σ.store fe fe.wk) h = some b →
      @ConLecheX86.Model.Ind.constsResolveFFastF2 RState T.I fe h σ = .ok (b, σ))
    (hres : ∀ (fe : EnvV) (x : KImg T.V) (σ : RState), KRep T.V fe x σ → ConLecheX86.Prove.View.RBase σ.store fe)
    (hC : crTopBoth.Meets 0 e) :
    (constsResolveDC T nd).Meets 0 e := by
  intro a R ra t hcall hargs hacc hstk
  obtain ⟨h14, h15, ⟨hdi, hlive⟩, hrep, hφ, -, hslack, hneed⟩ := hargs
  obtain ⟨hka, -, harea⟩ := hacc
  obtain ⟨hal, hdf, hm⟩ := hcall
  obtain ⟨hlen, hstp, hroom⟩ := L.memo a.fe a.x.img a.x.kept a.σ hrep.2.2.2.2
  obtain ⟨hn, hw, -⟩ := L.hnames a.fe a.x.img a.x.kept a.σ a.x.hs hrep.2.2.2.2 hrep.2.2.2.1
  have hargs' : crTopBoth.args (gOf T L a) t.noMem := by
    refine ⟨⟨h14, h15, hdi, hrep.1, L.env.ok a.fe a.σ.store a.x.img a.x.env hrep.2.2.1, ?_, hn, hw, L.num_ok _, ?_, ?_, ?_, hres a.fe a.x a.σ hrep⟩, hlen, hstp, hroom, ?_⟩
    · obtain ⟨w, hw'⟩ := Option.isSome_iff_exists.1 hlive
      exact ⟨w, ConLecheX86.Link.node?_of_viewE hw'⟩
    · show a.lo.toNat + 64 ≤ a.lim.toNat
      simp only [cStackSlack] at hslack; lia
    · show a.lo.toNat + 32 ≤ t.noMem.regs.rsp.toBitVec.toNat
      lia
    · show a.φ < 2 ^ 64
      simp only [fuelTop] at hφ; lia
    · show a.lo.toNat + 64 ≤ t.noMem.regs.rsp.toBitVec.toNat
      lia
  have hacc' : crTopBoth.acc (gOf T L a) t.noMem := by
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := acc_of T L.toUcLink a t.noMem hka harea hlen
    exact ⟨⟨c1, c2, c3, c4, L.accN a.S a.B a.x.kept hka.2.2.2.2, c8⟩, c5, c6, c7⟩
  have e1 : (constsResolveDC T nd).pre a t.noMem ∗ R ⊢
      crTopBoth.pre (gOf T L a) t.noMem ∗ (restV T L a ∗ R) := by
    rw [← sepConj_assoc]
    exact sepConj_mono_left (Entails.of_eq (pre_eq_cr T L nd a t.noMem))
  refine hC.use (x := gOf T L a) (R := restV T L a ∗ R)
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
    refine ⟨hend.1, ?_⟩
    refine SepProp.Satisfies.mono ?_ hmem
    rw [← sepConj_assoc]
    exact sepConj_mono_left (entails_anyHeap _)

end ConLecheX86.F2.Prove.F9.Uc
