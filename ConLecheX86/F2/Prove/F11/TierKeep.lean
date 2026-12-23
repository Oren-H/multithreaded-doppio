import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.TierKeep

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

variable (T : TierI)

section Forms

variable [XHost]

def ibKW {α β : Type} (sig : ISig α β) (m : α → EnvV → RM β) (wargs : IArgs T α → Prop) :
    Contract (IArgs T α) :=
  { ibWC T sig (fun _ => emp) m wargs with
    post := fun a t s => ∃∗ v : β, ∃∗ σ' : RState, ∃∗ x' : KImg T.V, ∃∗ φ' : Nat, ∃∗ rt' : BitVec 64,
      ⌜(m a.a a.fe a.σ = .ok (v, σ') ∧ sig.res v σ' s ∧ KRep T.V (sig.view a.a a.fe v) x' σ' ∧ IGeom T a.x x' ∧
        KAcc T.V a.S a.B x' ∧ a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img ∧ a.rt.toNat ≤ rt'.toNat ∧
        IbRoomOK a.rb rt' a.rl) ∧ x'.env = a.x.env⌝ ∗
      (KCells T.V a.S a.B x' ∗ KnotWords a.S a.lim φ' false ∗ IbRoom a.S a.rb rt' a.rl ∗ sig.xcells a.a ∗
        sig.out a.a v s a.rt rt' ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) }

/-- `ibKW` meets what `ibWC` meets with no written cells: its post is stronger. -/
theorem ibKW_pre {α β : Type} (sig : ISig α β) (m : α → EnvV → RM β) (wargs : IArgs T α → Prop) :
    (ibKW T sig m wargs).pre = (ibWC T sig (fun _ => emp) m wargs).pre := rfl

theorem wpS_callKW {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    {β γ : Type} {sig : ISig β γ} {m : β → EnvV → RM γ} {wargs : IArgs T β → Prop}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (ibKW T sig m wargs).Meets 0 f) (y : IArgs T β)
    (hmem : P ⊢ IAt T y y.x y.φ y.rt (sig.xcells y.a ∗ emp) s.regs.rsp.toBitVec F)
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
      φ' ≤ y.φ → ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img → y.rt.toNat ≤ rt'.toNat → IbRoomOK y.rb rt' y.rl → x'.env = y.x.env →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (IAt T y x' φ' rt' (sig.xcells y.a ∗ sig.out y.a v (afterCall s s').noMem y.rt rt')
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
  refine wpS_callR' htgt hc (x := y) (F := F) (D := 8) (by omega) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  · refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      ((KCells T.V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ false ∗ IbRoom y.S y.rb y.rt y.rl ∗
        (sig.xcells y.a ∗ emp) ∗ memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat)) ∗ F)
    simp only [IAt]
    rw [hsplit]
    xent
  · refine ⟨⟨?_, ?_, hregs, hrep, htop, hlo, ?_, hroom⟩, hw⟩
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · rw [hsp, hsub]; omega
  · intro s' _
    intro mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    delta ibKW at hh1
    simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨v, σ', x', φ', rt', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨⟨⟨hm, hres, hrep', hgeom, hacc', hext, hφ, hext_pk, hrt, hroom'⟩, henv⟩, hh1⟩ := hh1
    refine hret s' v σ' x' φ' rt' hm hres hrep' hgeom hacc' hext hφ hext_pk hrt hroom' henv mm ⟨hh, ?_, hh2⟩
    have e : (callEntry s 0).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := hsp
    rw [e] at hh1
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [IAt]; delta Reg64s.get64
    rw [hsplit]
    xent
  · intro ra a' s' hg hm'
    exact hend ra a' s' hg hm'
  · refine ⟨hacc, hracc, hxacc, ?_⟩
    rw [hsp]; exact harea
  · show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; omega)

/-- A give-up of an `ibKW` function. -/
theorem ibKW.out_end {α β : Type} {sig : ISig α β} {m : α → EnvV → RM β} {w : IArgs T α → Prop}
    {a : IArgs T α} {F : SepProp} {ra : Int64} {t st : MachineData} {pc : Int64}
    (ha : ConLecheX86.Prove.Exit.GiveUp pc) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ F) :
    (ibKW T sig m w).Outcome 0 a F ra t ⟨st, pc⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, hm⟩

/-- A callee's give-up is the `ibKW` function's. -/
theorem ibKW.out_end_of {α β : Type} {sig : ISig α β} {m : α → EnvV → RM β} {w : IArgs T α → Prop}
    {a : IArgs T α} {F : SepProp} {ra : Int64} {t t' st : MachineData} {pc : Int64}
    (h : ConLecheX86.Prove.Exit.GiveUpAt t' pc st) (h14 : t'.regs.r14 = t.regs.r14)
    (h15 : t'.regs.r15 = t.regs.r15) (hk : Kept t t') (hm : st.dmem ⊨ anyHeap ∗ F) :
    (ibKW T sig m w).Outcome 0 a F ra t ⟨st, pc⟩ :=
  Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans h h14 h15 hk, hm⟩

/-- The return of an `ibKW` function, reservation 0 (`ibC.out_ret` with the kept image). -/
theorem ibKW.out_ret {α β : Type} {sig : ISig α β} {m : α → EnvV → RM β} {w : IArgs T α → Prop}
    {a : IArgs T α} {F : SepProp} {ra : Int64} {t st : MachineData}
    (v : β) (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : (m a.a a.fe a.σ = .ok (v, σ') ∧ sig.res v σ' st.noMem ∧ KRep T.V (sig.view a.a a.fe v) x' σ' ∧
      IGeom T a.x x' ∧ KAcc T.V a.S a.B x' ∧ a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img ∧ a.rt.toNat ≤ rt'.toNat ∧
      IbRoomOK a.rb rt' a.rl) ∧ x'.env = a.x.env)
    (hm : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗
      ((KCells T.V a.S a.B x' ∗ KnotWords a.S a.lim φ' false ∗ IbRoom a.S a.rb rt' a.rl ∗ sig.xcells a.a ∗
        sig.out a.a v st.noMem a.rt rt' ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ F)) :
    (ibKW T sig m w).Outcome 0 a F ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x'
    (Entails.sepExists_right φ' (Entails.sepExists_right rt' (SepProp.pure_intro hres)))))

/-- **A function that meets `ibKW` meets `ibWC` with no written cells**: the same pre, arguments and access
facts; the post drops `x'.env = a.x.env`. -/
theorem ibKW.toWC {α β : Type} {sig : ISig α β} {m : α → EnvV → RM β} {wargs : IArgs T α → Prop} {d : Nat}
    {f : Int64} (h : (ibKW T sig m wargs).Meets d f) : (ibWC T sig (fun _ => emp) m wargs).Meets d f := by
  refine Contract.Meets.refine h ?_
  intro y t _ R hargs hacc _
  refine ⟨y, emp, ?_, hargs, hacc, ?_, fun _ h => h, fun _ _ h => h⟩
  · rw [sepConj_emp]; exact fun _ h => h
  · intro s
    rw [sepConj_emp]
    refine sepExists_elim fun v => Entails.sepExists_right v ?_
    refine sepExists_elim fun σ' => Entails.sepExists_right σ' ?_
    refine sepExists_elim fun x' => Entails.sepExists_right x' ?_
    refine sepExists_elim fun φ' => Entails.sepExists_right φ' ?_
    refine sepExists_elim fun rt' => Entails.sepExists_right rt' ?_
    intro mm hmm
    rw [pure_sepConj] at hmm ⊢
    exact ⟨hmm.1.1, hmm.2⟩

theorem ibKW.toC {α β : Type} {sig : ISig α β} {m : α → EnvV → RM β} {d : Nat}
    {f : Int64} (h : (ibKW T sig m (fun _ => True)).Meets d f) : (ibC T sig m).Meets d f := by
  refine Contract.Meets.refine h ?_
  intro y t _ R hargs hacc _
  refine ⟨y, emp, ?_, ⟨hargs, trivial⟩, hacc, ?_, fun _ h => h, fun _ _ h => h⟩
  · show (ibC T sig m).pre y t.noMem ⊢ (ibWC T sig (fun _ => emp) m (fun _ => True)).pre y t.noMem ∗ emp
    simp only [ibC, ibWC, sepConj_emp]
    exact fun _ h => h
  · intro s
    rw [sepConj_emp]
    refine sepExists_elim fun v => Entails.sepExists_right v ?_
    refine sepExists_elim fun σ' => Entails.sepExists_right σ' ?_
    refine sepExists_elim fun x' => Entails.sepExists_right x' ?_
    refine sepExists_elim fun φ' => Entails.sepExists_right φ' ?_
    refine sepExists_elim fun rt' => Entails.sepExists_right rt' ?_
    intro mm hmm
    rw [pure_sepConj] at hmm ⊢
    exact ⟨hmm.1.1, hmm.2⟩

end Forms

end ConLecheX86.F2.Prove.F11
