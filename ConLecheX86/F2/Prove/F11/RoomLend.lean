import ConLecheX86.F2.Prove.F11.TierLendW
import ConLecheX86.Prove.F11.RoomLend
import ConLecheX86.Prove.F11.RoomRegain
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

variable (T : TierI) [XHost]

/-! ## `lendKeep`'s read-only cells, bounded by the room -/

/-- **`lendKeep_noRO` with a room**: every read-only cell the kept part can hold lies inside the room, provided
the callee's `out` only puts them there. The two facts the `out` may lean on -- `a.rt ≤ rt'` and
`IbRoomOK a.rb rt' a.rl` -- come from `lendKeep`'s own pure conjunct, so the room may be the whole handed room
`[a.rt, a.rl)` even though `rt'` is bound inside.

**The out is asked about at `a.rt` only, and must be.** `lendKeep` applies `sig.out` at the room top the caller
handed over, so that is the only instance this proof needs -- and the only one a caller can give: an out that
names its own room base, as `cbIC`'s does, admits a read-only cell below `a.rt` for an unrelated `rt` and is NOT
`ROInside a.rt …` there. Do not generalise the `a.rt` argument back. -/
theorem lendKeep_roInside {β γ : Type} {sig : ISig β γ} {m : β → EnvV → RM γ}
    (a : IArgs T β) (t s : MachineData)
    (hout : ∀ v s' rt', a.rt.toNat ≤ rt'.toNat → IbRoomOK a.rb rt' a.rl →
      ROInside a.rt (a.rl.toNat - a.rt.toNat) (sig.out a.a v s' a.rt rt')) :
    ROInside a.rt (a.rl.toNat - a.rt.toNat) (lendKeep T sig m a t s) := by
  unfold lendKeep
  refine ROInside.sepExists fun v => ROInside.sepExists fun σ' => ROInside.sepExists fun x' =>
    ROInside.sepExists fun φ' => ROInside.sepExists fun rt' => ROInside.pure_sepConj fun hφ => ?_
  exact (ROInside.of_noRO (T.cells_noRO _ _ _)).sepConj
    ((ROInside.of_noRO (KnotWords_noRO _ _ _ _)).sepConj
      ((ROInside.of_noRO (IbRoom_noRO _ _ _ _)).sepConj
        ((hout v s rt' hφ.2.2.2.2.2.2.2.2.1 hφ.2.2.2.2.2.2.2.2.2).sepConj
          (ROInside.of_noRO (SepProp.NoRO.memRegion _ _)))))

/-! ## The lending contract and the call rule -/

theorem ibWC_lendR {β γ : Type} {sig : ISig β γ} {wpre : β → SepProp} {m : β → EnvV → RM γ}
    {wargs : IArgs T β → Prop} {f : Int64}
    (hc : (ibWC T sig wpre m wargs).Meets 0 f) (y : IArgs T β) (Own Lent X : SepProp)
    (hout : ∀ (a : IArgs T β) v s' rt', a.rt.toNat ≤ rt'.toNat → IbRoomOK a.rb rt' a.rl →
      ROInside a.rt (a.rl.toNat - a.rt.toNat) (sig.out a.a v s' a.rt rt'))
    (hl : Lends Own Lent) (hx : Lent ∗ X ⊢ sig.xcells y.a) :
    (lendC (ibWC T sig wpre m wargs) (fun _ _ => Own) (lendPassW T y X (wpre y.a))
      (lendKeep T sig m)).Meets 0 f := by
  refine meets_lend_room hc (fun _ _ => Own) (fun _ _ => Lent)
    (lendPassW T y X (wpre y.a)) (lendKeep T sig m) (fun a _ => a.rt)
    (fun a _ => a.rl.toNat - a.rt.toNat) (fun _ _ => hl) ?_ (post_lendKeep T sig m)
    (fun a t s => lendKeep_roInside T a t s (fun v s' rt' => hout a v s' rt')) ?_
  ·
    intro a t
    simp only [lendPassW, ibWC]
    rw [sepConj_pure_left_comm]
    refine pure_elim fun ha => ?_
    subst ha
    refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_left (sepConj_mono_left hx)))))
    xent
  ·
    intro a t
    simp only [lendPassW, IbRoom]
    exact room_of_right (room_of_right (room_of_right (room_of_left (room_of_right (room_of_right
      (room_of_right (room_self a.rt (a.rl.toNat - a.rt.toNat))))))))

theorem wpS_callIW_lendR {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    {β γ : Type} {sig : ISig β γ} {wpre : β → SepProp} {m : β → EnvV → RM γ} {wargs : IArgs T β → Prop}
    (hout : ∀ (a : IArgs T β) v s' rt', a.rt.toNat ≤ rt'.toNat → IbRoomOK a.rb rt' a.rl →
      ROInside a.rt (a.rl.toNat - a.rt.toNat) (sig.out a.a v s' a.rt rt'))
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (ibWC T sig wpre m wargs).Meets 0 f) (y : IArgs T β) (Own Lent X : SepProp)
    (hl : Lends Own Lent) (hx : Lent ∗ X ⊢ sig.xcells y.a) (hdup : X ⊢ X ∗ X)
    (hmem : P ⊢ IAt T y y.x y.φ y.rt ((Own ∗ X) ∗ wpre y.a) s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hregs : sig.regs y.σ y.a (callEntry s 0).noMem)
    (hrep : KRep T.V y.fe y.x y.σ) (htop : y.φ ≤ fuelTop)
    (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (hneed : y.lo.toNat + sig.need + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hroom : IbRoomOK y.rb y.rt y.rl) (hw : wargs y)
    (hacc : KAcc T.V y.S y.B y.x) (hracc : IbRoomAcc y.S y.rt y.rl) (hxacc : sig.xacc y.a)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (v : γ) (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64),
      m y.a y.fe y.σ = .ok (v, σ') → sig.res v σ' (afterCall s s').noMem →
      KRep T.V (sig.view y.a y.fe v) x' σ' → IGeom T y.x x' → KAcc T.V y.S y.B x' → y.σ.store.Ext σ'.store →
      φ' ≤ y.φ → ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img → y.rt.toNat ≤ rt'.toNat → IbRoomOK y.rb rt' y.rl →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (IAt T y x' φ' rt' ((Own ∗ X) ∗ sig.out y.a v (afterCall s s').noMem y.rt rt')
          s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hsp := F7.callEntry_rsp s 0
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by omega), hsub]
  refine wpS_callR' htgt (ibWC_lendR T hc y Own Lent X hout hl hx) (x := y) (F := X ∗ F) (D := 8)
    (by omega) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  · refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      ((Own ∗ (⌜y = y⌝ ∗ (KCells T.V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ false ∗ IbRoom y.S y.rb y.rt y.rl ∗
        (X ∗ wpre y.a) ∗ memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat)))) ∗ (X ∗ F))
    rw [pure_sepConj_of_true rfl]
    simp only [IAt]
    rw [hsplit]
    refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
      (sepConj_mono_left (sepConj_mono_right hdup)))))) ?_
    xent
  · refine ⟨⟨?_, ?_, hregs, hrep, htop, hlo, ?_, hroom⟩, hw⟩
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · rw [hsp, hsub]; omega
  · intro s' _
    intro mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [lendC, lendKeep] at hh1
    simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨v, σ', x', φ', rt', hh1⟩ := hh1
    dsimp only at hh1
    rw [show ∀ (A B C D : SepProp), (A ∗ ((B ∗ (C ∗ D)) ∗ (X ∗ F))) = (C ∗ (A ∗ ((B ∗ D) ∗ (X ∗ F)))) from
      fun A B C D => by ac_rfl, pure_sepConj] at hh1
    obtain ⟨⟨hm, hres, hrep', hgeom, hacc', hext, hφ, hext_pk, hrt, hroom'⟩, hh1⟩ := hh1
    refine hret s' v σ' x' φ' rt' hm hres hrep' hgeom hacc' hext hφ hext_pk hrt hroom' mm ⟨hh, ?_, hh2⟩
    have e : (callEntry s 0).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := hsp
    rw [e] at hh1
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [IAt]
    delta Reg64s.get64
    rw [hsplit]
    xent
  · intro ra a' s' hg hm'
    exact hend ra a' s' hg (ConLecheX86.Prove.F7.any_absorb hm')
  · refine ⟨hacc, hracc, hxacc, ?_⟩
    rw [hsp]; exact harea
  · show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; omega)

/-- `xcallIWLR2 hout hc with y Own Lent X (frame := f)`: a call to an `ibWC` F11 function with lending
whose post keeps read-only cells inside a room (`wpS_callIW_lendR`). -/
syntax "xcallIWLR2 " term:max term:max " with " term:max term:max term:max term:max
  " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallIWLR2 $hout $h with $y $o $l $x (frame := $f)) =>
    `(tactic| refine ConLecheX86.F2.Prove.F11.wpS_callIW_lendR _ (F := ?$f:ident) $hout (by xtgt) $h $y $o $l $x
      ?hl ?hx ?hdup ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hw ?hacc ?hracc ?hxacc
      ?harea ?hal ?hdf ?hret ?hend)

end ConLecheX86.F2.Prove.F11
