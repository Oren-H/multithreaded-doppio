import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.Env.InstallVW
import ConLecheX86.Compose.Bridge.RefineRes
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockRep
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Prove.Env.InstallCv
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.F2.Prove.Env.InstallV
import ConLecheX86.F2.Prove.Env.InstallW
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open_if_ns ConLecheX86.Prove.F9.Arms
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.F2.Prove.Env.InstallV (installVC IVArgs)

namespace ConLecheX86.F2.Compose.Supply.Edges
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Supply

variable [XHost] (A : ArmsIR) (K : ConLecheX86.Prove.Env.InstallW.Kind) (tag : Nat)

structure InstallLink where
  /-- the view's ghost values, read off the arms' ghost and the machine state -/
  y : AArgsR A RecK → MachineData → IVArgs
  /-- the cells of the arms' view the wrapper does not touch, and the stack area -/
  F : AArgsR A RecK → MachineData → SepProp
  /-- the arms' cells split into the view's cells and that frame -/
  pre : ∀ (x : AArgsR A RecK) (t : MachineData), (installCR A tag).args x t → (installCR A tag).acc x t →
    ((installCR A tag).pre x t ⊢ (installVC K tag).pre (y x t) t ∗ F x t)
  /-- the view's args, from the arms' args, the freshness, and a state the arms' cells hold.

  The last hypothesis is what makes the field provable at a concrete view, and it costs nothing: the view
  form's args ask for `CvPre` — the store image, the ENV
  representation, the H area's slots, the literal names, `LitView` — and NONE of those is in the arms' args.
  At the whole view they are the pure part of the arms' CELLS (`PureW`, extracted by `split_inst`'s
  `⌜PureW …⌝`), so the obligation needs a memory that satisfies the caller's pre. `meets_refine_res` hands exactly that to its own obligation, so the bridge passes it
  through and nothing new is assumed. -/
  args : ∀ (x : AArgsR A RecK) (t : MachineData) (m : Mem 64) (R : SepProp),
    (installCR A tag).args x t → (installCR A tag).acc x t → InstallFreshR A x →
    m ⊨ (installCR A tag).pre x t ∗ R → (installVC K tag).args (y x t) t
  /-- the view's access facts, from the arms' and a state the arms' cells hold.

  The memory is here for the same reason as in `args`: at the whole view the wrapper's access facts follow from
  the arms' STATIC region facts only together with the view's pure part, and the pure part lives inside the cells. -/
  acc : ∀ (x : AArgsR A RecK) (t : MachineData) (m : Mem 64) (R : SepProp),
    (installCR A tag).args x t → (installCR A tag).acc x t →
    m ⊨ (installCR A tag).pre x t ∗ R → (installVC K tag).acc (y x t) t
  /-- the arms' post from the view's post, its result and that frame: the model link lives here.

  The memory is here for the third time and for the same reason: the arms' post asks the view of the INSTALLED
  state, which is the view's pure part at that state, and that is proved from the pure part at the ENTRY state, which again lives inside the caller's cells. -/
  post : ∀ (x : AArgsR A RecK) (t s : MachineData) (m : Mem 64) (R : SepProp),
    (installCR A tag).args x t → (installCR A tag).acc x t →
    (installVC K tag).res (y x t) t s → m ⊨ (installCR A tag).pre x t ∗ R →
    ((installVC K tag).post (y x t) t s ∗ F x t ⊢ (installCR A tag).post x t s)

theorem installC_of_installVC {l : Int64} (L : InstallLink A K tag)
    (h : (installVC K tag).Meets 0 l) : (installCR A tag).Meets 0 l := by
  refine ConLecheX86.Compose.Bridge.RefineRes.meets_refine_res h ?_
  intro x t m R hargs hacc hm
  exact ⟨L.y x t.noMem, L.F x t.noMem, L.pre x t.noMem hargs hacc,
    L.args x t.noMem m R hargs hacc hargs.2.2.1.2.2.1 hm,
    L.acc x t.noMem m R hargs hacc hm, fun s hres => L.post x t.noMem s m R hargs hacc hres hm,
    fun _ _ => trivial, fun _ _ he => he⟩

end ConLecheX86.F2.Compose.Supply.Edges
