import ConLecheX86.F2.Prove.F11.RfvPolicy
import ConLecheX86.F2.Prove.F11.RfvBC
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.F2.Model2.Spine
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.FvAtMStable
import ConLecheX86.F2.Prove.F11.HoleMStable

open Kraken.X64

open Kraken.X64
namespace ConLecheX86.F2.Prove.F11.RfvB.FvAtM

open ConLecheX86.F2.Prove.F11.Rfv.FvAtM (stable_mono)

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Rfv
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind
open ConLecheX86.F2.Prove.F11.Replace.RfvAux
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace
section Walk

variable {f : FvMap}

end Walk

/-- **`RfvP` survives a growth of the store**, at every level. -/
theorem rfvP_mono {F : FvMap} {st st' : Store} (hwf : st.WF2) (hx : Ext st st') (hw : st'.WF2)
    {key : BitVec 64} {res : BitVec 32} (h : RfvP F st key res) : RfvP F st' key res :=
  fun h' n a b c => stable_mono (h h' n a b c) hwf hx hw

end ConLecheX86.F2.Prove.F11.RfvB.FvAtM
