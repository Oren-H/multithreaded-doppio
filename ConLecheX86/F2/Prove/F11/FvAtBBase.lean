import ConLecheX86.F2.Prove.F11.FvAtBStable
import ConLecheX86.F2.Prove.F11.RfvBCode
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Acc2
import X86WP.Loop.Tactic
import X86WP.Mech.Conseq
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.RfvBC
import ConLecheX86.F2.Prove.F11.RfvPolicy
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.FvAtMBase

open Kraken.X64

open Kraken.X64
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)
namespace ConLecheX86.F2.Prove.F11.RfvB.FvAtM

open ConLecheX86.F2.Prove.F11.Replace (fvAt_hole)
open ConLecheX86.F2.Prove.F11.Rfv.FvAtM (frame_open)

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Rfv

open ConLecheX86.F2.Prove.F11.RfvBCode
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace
/-- The fragment of `ib_fv_map_at`: its entry block and its five local blocks (the tail jump's target
`ib_nest_hole_img` is outside: an exit). -/
def fvCode : Program := b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19

variable [XHost]

theorem fvCode_infix {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RfvBCode.code k) :
    XInfixAt fvCode (k + (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13).length) := by
  have e : ConLecheX86.F2.Prove.F11.RfvBCode.code = (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13) ++
      (fvCode ++ (b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26 ++ b27)) := by
    simp only [ConLecheX86.F2.Prove.F11.RfvBCode.code, fvCode, List.append_assoc]
  rw [e] at hk
  exact (XInfixAt.append_right hk).append_left

theorem rc_open {V : Tables2} {S B M : BitVec 64} {x : RA V} {img : StoreImg2} {vi : V.Img}
    {ws : List (BitVec 64)} {f : FvMap} (hF : x.F = f) {α : Sort _} {φ : α → Prop} {G : α → SepProp}
    (hP : FvRO M f ⊢ ∃∗ w, ⌜φ w⌝ ∗ G w) :
    RCells S B M x img vi ws ⊢ ∃∗ w, ⌜φ w⌝ ∗
      (StoreCells2 B S img ∗ V.cells S vi ∗ WalkCells S x.lim x.gen x.wbase ws ∗ G w) := by
  unfold RCells; rw [hF]
  exact frame_open (frame_open (frame_open hP))

theorem rc_close {V : Tables2} {S B M : BitVec 64} {x : RA V} {img : StoreImg2} {vi : V.Img}
    {ws : List (BitVec 64)} {f : FvMap} (hF : x.F = f) {G : SepProp} (hG : G ⊢ FvRO M f) :
    StoreCells2 B S img ∗ V.cells S vi ∗ WalkCells S x.lim x.gen x.wbase ws ∗ G ⊢ RCells S B M x img vi ws := by
  unfold RCells; rw [hF]
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right hG))

inductive Cut | entry

def cuts (V : Tables2) (dm dd : Nat) (x : RA V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "ib_fv_map_at_b"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ s.regs.rdi = t.regs.rdi ∧ (fvAtC V dm dd).args x s ∧
        (fvAtC V dm dd).acc x s ∧ StackOK dd s ∧ dd < 2 ^ 64
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ ((fvAtC V dm dd).pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

theorem fv_exh {V : Tables2} {dm dd : Nat} {x : RA V} {R : SepProp} {ra : Int64} {t s : MachineData}
    {m : DataMem} (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false)
    (hk : Kept t s) (hm : m ⊨ anyHeap ∗ R) :
    (fvAtC V dm dd).Outcome dd x R ra t ⟨{ s with dmem := m }, Kraken.Labels.label! "cl_exhausted"⟩ :=
  Or.inr ⟨⟨GiveUp.exhausted, h14, h15, hdf, hk⟩, hm⟩

theorem fv_ret {V : Tables2} {dm dd : Nat} {x : RA V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hd : dd < 2 ^ 64) (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    {o : Option Handle} {st' : Store} {img' : StoreImg2} {vi' : V.Img} {ws' : List (BitVec 64)}
    (h1 : fvAt (ConLecheX86.Prove.F11.Replace.FvMap.atLevel x.F t.regs.r12.toBitVec.toNat) t.regs.rdi.toBitVec.toNat x.st = some (o, st'))
    (h2 : st.regs.rax.toBitVec.toNat = optH o) (h3 : RAfter t.regs.r14.toBitVec x st' img' vi' ws')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
        (RCells t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rbx.toBitVec x img' vi' ws' ∗ R)) :
    (fvAtC V dm dd).Outcome dd x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨by rw [hrsp]; rfl, hdf, hsaved, sysv_ret_mem (by lia) ?_⟩, hkept, trivial⟩
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono_left ?_))) hm
  exact Entails.sepExists_right o (Entails.sepExists_right st' (Entails.sepExists_right img'
    (Entails.sepExists_right vi' (Entails.sepExists_right ws' (pure_intro ⟨h1, h2, h3⟩)))))

omit [XHost] in
theorem rafter_same {V : Tables2} {dm dd : Nat} {x : RA V} {t : MachineData} {S : BitVec 64}
    (he : REntry dm dd x t) (hv : V.acc S x.vi) : RAfter S x x.st x.img x.vi x.ws := by
  obtain ⟨a1, a2, _, _, _, a6, _, a8, a9, _⟩ := he
  exact ⟨a1, a2, hv, Grow2.refl _, a6, a8, a9, fun k _ _ => LiveFrom.refl k x.gen x.ws⟩

/-- The posts: `holeC`'s at the jump state `s` is `fvAtC`'s at the entry `t` for a hole map (`fvAt` at a hole map's
level is `holeS`), when the jump keeps `rbx r12 r14 r15 rdi`. -/
theorem post_hole {V : Tables2} {dm dd : Nat} {x : RA V} {t s u : MachineData} {ctx : NestCtx}
    {prog : List NestHole} {N : Nat} (hF : x.F = .holeImg ctx prog N) (hbx : s.regs.rbx = t.regs.rbx)
    (h12 : s.regs.r12 = t.regs.r12) (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (hdi : s.regs.rdi = t.regs.rdi) :
    (holeC V dm dd).post x s.noMem u ⊢ (fvAtC V dm dd).post x t.noMem u := by
  intro h hh
  obtain ⟨o, st', img', vi', ws', hh⟩ := hh
  refine ⟨o, st', img', vi', ws', ?_⟩
  dsimp only at hh ⊢
  rw [pure_sepConj] at hh ⊢
  obtain ⟨⟨h1, h2, h3⟩, hh⟩ := hh
  have hl : ∀ n, ConLecheX86.Prove.F11.Replace.FvMap.atLevel (.holeImg ctx prog N) n = .holeImg ctx prog n := fun _ => rfl
  refine ⟨⟨?_, h2, ?_⟩, ?_⟩
  · rw [hF, hl, fvAt_hole, ← h12, ← hdi]; exact h1 ctx prog N hF
  · rw [← h14]; exact h3
  · rw [← h14, ← h15, ← hbx]; exact hh

/-- **The tail jump's outcome**: an outcome of `ib_nest_hole_img` entered at the jump state `s` is one of
`ib_fv_map_at` entered at `t`. -/
theorem hole_out {V : Tables2} {dm dd : Nat} {x : RA V} {R : SepProp} {ra : Int64} {t s : MachineData}
    {st : MachineState} {ctx : NestCtx} {prog : List NestHole} {N : Nat} (hF : x.F = .holeImg ctx prog N)
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hkept : Kept t s)
    (hdi : s.regs.rdi = t.regs.rdi) (h : (holeC V dm dd).Outcome dd x R ra s st) :
    (fvAtC V dm dd).Outcome dd x R ra t st := by
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have kt : ∀ {u : MachineData}, Kept s u → Kept t u := fun hk =>
    ⟨hk.1.trans hkept.1, hk.2.1.trans hkept.2.1, hk.2.2.1.trans hkept.2.2.1, hk.2.2.2.trans hkept.2.2.2⟩
  rcases h with ⟨hpc, ⟨hrsp, hdf, hsv, hm⟩, hk, -⟩ | ⟨⟨hg, h14', h15', hdf', hk'⟩, hm⟩
  · refine Or.inl ⟨hpc, ⟨by rw [hrsp, hsp], hdf, ?_, ?_⟩, kt hk, trivial⟩
    · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hsv
      exact ⟨b1.trans hbx, b2.trans hbp, b3.trans h12, b4.trans h13, b5.trans h14, b6.trans h15⟩
    · rw [hsp] at hm
      exact Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ hm' => Std.ExtHashMap.sep_mono (fun _ h => h)
        (fun _ hm'' => Satisfies.mono (sepConj_mono_left (post_hole hF hbx h12 h14 h15 hdi)) hm'') hm') hm
  · exact Or.inr ⟨⟨hg, h14'.trans h14, h15'.trans h15, hdf', kt (u := st.data.noMem) hk'⟩, hm⟩

end ConLecheX86.F2.Prove.F11.RfvB.FvAtM
