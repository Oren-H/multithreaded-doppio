import ConLecheX86.F2.Prove.F11.Blk.InstallIBCuts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockRep
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.Prove.F11.Blk.InstallIBFrame

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Blk.IIns
open_if_ns ConLecheX86.Prove.F11.Blk.IIns
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11.Blk.IIns

open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Blk

namespace NoWrExtend

open_if_ns ConLecheX86.Prove.F11.Blk.IIns.NoWrExtend
end NoWrExtend

theorem MidFire.step [XHost] {T : TierI} {a : IArgs T InA} {dl : BitVec 64} {m m' : Mid T} {c : CInfoH}
    {nw : List (BitVec 64)} {fv : RecRuleFireH}
    (h : MidFire T a dl m)
    (hcs : m'.cs = m.cs ++ [c])
    (hdws : m'.dws = m.dws.take (1 + 8 * m.cs.length) ++ nw ++ m.dws.drop (9 + 8 * m.cs.length))
    (hn8 : nw.length = 8) (hlen : 9 + 8 * m.cs.length ≤ m.dws.length)
    (hW : ∀ e ∈ midWR T a dl m, e ∈ midWR T a dl m')
    (hx : m.σ.store.Ext m'.σ.store)
    (hnew : FireE a.a.b a.a.R (midWR T a dl m') nw fv c)
    (hfl : ConLecheX86.Prove.F7.FireLive m'.σ.store fv) : MidFire T a dl m' := by
  obtain ⟨fvs, hl, hfe, hlive⟩ := h
  obtain ⟨σ', x', φ', cs', tbs', dws', rws', wrs'⟩ := m'
  dsimp only at hcs hdws hx hfl
  subst hcs hdws
  refine ⟨fvs ++ [fv], by simp [hl], fun j hj hj' => ConLecheX86.Prove.F11.Blk.IIns.fire_step hW hn8 hlen hl hfe hnew j hj hj', ?_⟩
  · intro f hf
    rcases List.mem_append.1 hf with hf | hf
    · exact ConLecheX86.Prove.F7.FireLive.ext hx (hlive f hf)
    · rw [List.mem_singleton.1 hf]; exact hfl

end ConLecheX86.F2.Prove.F11.Blk.IIns
