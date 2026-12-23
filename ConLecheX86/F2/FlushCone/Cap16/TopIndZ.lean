import ConLecheX86.F2.FlushCone.Cap16.PromoteZero
import ConLecheX86.F2.FlushCone.Cap16.TopEnvFrame
import ConLecheX86.F2.FlushCone.Cap16.PromoteArea
import ConLecheX86.F2.FlushCone.Cap16.PromoteCode2
import ConLecheX86.F2.FlushCone.Cap16.PartPromoteGo2
import ConLecheX86.F2.Flush.PromoteStmt
import ConLecheX86.F2.Flush.TiledS2Flush
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.FlushCone.Cap16.PromoteArea
import ConLecheX86Text.Checker3C16
import ConLecheX86.Prove.F11.Tac

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ConLecheX86.F2.Prove.Cap16.IndZ
open_if_ns ConLecheX86.Prove.Cap16.IndZ
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16

open ConLecheX86.F2.Prove.Cap16.Zero74
open_if_ns ConLecheX86.F2.Prove.Cap16

variable [XHost]

def listZ (V : Tables2) : Contract (ListArgs V) :=
  { listC V with
    args := fun x t => t.regs.rdi.toBitVec.toNat = x.off ∧ (x.off = 0 → x.hs = []) ∧ x.off < 2 ^ 32 ∧
      StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧ x.st.WF2 ∧ (x.sb ≤ 2 ^ 32 ∧ SrcIs V x.src) ∧ LitResOK x.st x.lr ∧
      ScratchOK x.src x.img.us x.sus ∧ SrcAgree x.src x.st x.sb ∧ x.img.limit ≤ x.sb ∧
      (∀ h ∈ x.hs, x.sb ≤ h.toNat → h.toNat < x.src.top ∧ (x.src.node? h.toNat).isSome) ∧
      x.hs.length < 2 ^ 32 ∧ ConLecheX86.Prove.F5c.StackFit x.lo x.lim t.regs.rsp.toBitVec needList ∧
      ConLecheX86.Model.Store.PadsOK2 x.st x.img.us }

/-- **At offset 0 the caller's cells are `listC`'s post** at the entry's store and images, with the empty list
and nothing promoted. -/
theorem zero_post {V : Tables2} (x : ListArgs V) (t s : MachineData) (R : SepProp)
    (hhs : x.hs = []) (hok : StoreImgOK2 x.st x.img) (hvok : V.ok x.st x.img x.vi) (hlr : LitResOK x.st x.lr)
    (hsok : ScratchOK x.src x.img.us x.sus) (hsag : SrcAgree x.src x.st x.sb)
    (hva : V.acc t.regs.r14.toBitVec x.vi) (hpads : ConLecheX86.Model.Store.PadsOK2 x.st x.img.us) :
    emp ∗ ((listC V).pre x t ∗ R) ⊢ (listC V).post x t s ∗ R := by
  rw [SepProp.emp_sepConj]
  refine sepConj_mono_left ?_
  have hP : PromotedList x.sb x.src x.st x.st x.ns (x.hs.map (·.toNat)) := by
    simp only [ConLecheX86.F2.Prove.Cap16.RunArgs.ns, hhs, List.map_nil]
    exact PromotedList.nil
  refine Entails.trans ?_ (sepExists_intro x.st)
  refine Entails.trans ?_ (sepExists_intro x.img)
  refine Entails.trans ?_ (sepExists_intro x.vi)
  refine Entails.trans ?_ (sepExists_intro x.hs)
  exact pure_intro ⟨hP, hok, hvok, hva, Grow2.refl _, hlr, hsok, hsag, rfl,
    (fun hh v h1 h2 => by rw [h1] at h2; cases h2), rfl,
    fun _ hP hlt => absurd hlt (Nat.not_lt.mpr hP), hpads⟩

/-- **`listZ` from `listC` and the zero path.** -/
theorem listZ_meets {V : Tables2} {e : Int64} (h : (listC V).Meets 0 e) (h0 : zeroC.Meets 0 e) :
    (listZ V).Meets 0 e := by
  intro x R ra t hcall hargs hacc hstk
  obtain ⟨hdi, hz, h32, hok, hvok, hwf, hsb, hlr, hsok, hsag, hlim, hlive, hlen, hfit, hpads⟩ := hargs
  by_cases h0' : x.off = 0
  · have hhs := hz h0'
    have hcall' : Kraken.X64.SysV.Call 0
        (SepProp.Satisfies (zeroC.pre () t.noMem ∗ ((listC V).pre x t.noMem ∗ R))) ra t := by
      show Kraken.X64.SysV.Call 0 (SepProp.Satisfies (emp ∗ ((listC V).pre x t.noMem ∗ R))) ra t
      rw [SepProp.emp_sepConj]
      exact hcall
    have hdi0 : zeroC.args () t.noMem := by
      show t.noMem.regs.rdi.toBitVec.toNat = 0
      rw [hdi, h0']
    refine eventually_trans _ _ _ _ (h0 () _ ra t hcall' hdi0 trivial hstk) ?_
    intro st ho
    refine Eventually.done _ ?_
    rcases ho with ⟨hpc, ⟨hr1, hr2, hr3, hr4⟩, hk, -⟩ | ⟨hf, -⟩
    · refine Or.inl ⟨hpc, ⟨hr1, hr2, hr3, ?_⟩, hk, trivial⟩
      exact Std.ExtHashMap.sep_mono (fun _ h => h) (fun m' hm' => Std.ExtHashMap.sep_mono (fun _ h => h)
        (fun m hm => Satisfies.mono (zero_post x t.noMem st.data.noMem R hhs hok hvok hlr hsok hsag hacc.2.1 hpads) hm)
        hm') hr4
    · exact absurd hf id
  · exact h x R ra t hcall ⟨hdi, h0', h32, hok, hvok, hwf, hsb, hlr, hsok, hsag, hlim, hlive, hlen, hfit, hpads⟩
      hacc hstk

end ConLecheX86.F2.Prove.Cap16.IndZ
