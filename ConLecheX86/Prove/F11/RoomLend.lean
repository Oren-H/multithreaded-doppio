import ConLecheX86.Prove.F11.TierLendW
import ConLecheX86.Prove.F11.RoomRegain

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace X86WP.Heap

open SepProp Lend

universe v

/-! ## The two side conditions -/

def ROInside (base : BitVec 64) (len : Nat) (Q : SepProp) : Prop :=
  ∀ h, Q.holds h → ∀ a b, h.phys a = some (.ro b) → InRegion base len a

theorem ROInside.of_noRO {base : BitVec 64} {len : Nat} {Q : SepProp} (h : SepProp.NoRO Q) :
    ROInside base len Q :=
  fun hh hq a b hc => absurd hc (h hh hq a b)

theorem ROInside.sepConj {base : BitVec 64} {len : Nat} {A B : SepProp}
    (hA : ROInside base len A) (hB : ROInside base len B) : ROInside base len (A ∗ B) := by
  rintro _ ⟨g₁, g₂, _, rfl, hAh, hBh⟩ a b hc
  simp only [Heap.union_phys] at hc
  cases hg : g₁.phys a with
  | none => rw [hg, Option.none_or] at hc; exact hB g₂ hBh a b hc
  | some c => rw [hg, Option.some_or] at hc; cases hc; exact hA g₁ hAh a b hg

theorem ROInside.sepExists {base : BitVec 64} {len : Nat} {α : Sort v} {P : α → SepProp}
    (h : ∀ x, ROInside base len (P x)) : ROInside base len (sepExists P) := by
  rintro hh ⟨x, hx⟩ a b hc
  exact h x hh hx a b hc

/-- A pure fact beside an assertion: the fact is available when the rest is judged. -/
theorem ROInside.pure_sepConj {base : BitVec 64} {len : Nat} {φ : Prop} {B : SepProp}
    (h : φ → ROInside base len B) : ROInside base len (SepProp.pure φ ∗ B) := by
  rintro _ ⟨hp, hb, _, rfl, ⟨rfl, hφ⟩, hBh⟩ a b hc
  simp only [Heap.union_phys, Heap.empty, Option.none_or] at hc
  exact h hφ hb hBh a b hc

/-- Where an owned region sits, a heap holding it has a read-write cell. -/
theorem memRegion_phys_rw {h : Heap} {base : BitVec 64} {len : Nat}
    (hh : (memRegion base len ∗ anyHeap).holds h) {a : BitVec 64} (hin : InRegion base len a) :
    ∃ b, h.phys a = some (.rw b) := by
  obtain ⟨hr, hx, _, hu, ⟨f, hrf⟩, _⟩ := hh
  refine ⟨f a, ?_⟩
  have hreg : hr.phys a = some (.rw (f a)) := by
    rw [hrf]; simp only [regionHeap]; rw [if_pos hin]
  rw [hu, Heap.union_phys, hreg, Option.some_or]

/-- A part that holds the room gives the whole conjunction the room. -/
theorem room_of_left {A B : SepProp} {base : BitVec 64} {len : Nat}
    (h : A ⊢ memRegion base len ∗ anyHeap) : A ∗ B ⊢ memRegion base len ∗ anyHeap := by
  refine entails_trans (sepConj_mono_left h) ?_
  rw [sepConj_assoc]
  exact sepConj_mono_right (entails_anyHeap _)

theorem room_of_right {A B : SepProp} {base : BitVec 64} {len : Nat}
    (h : B ⊢ memRegion base len ∗ anyHeap) : A ∗ B ⊢ memRegion base len ∗ anyHeap := by
  rw [sepConj_comm]
  exact room_of_left h

theorem room_self (base : BitVec 64) (len : Nat) : memRegion base len ⊢ memRegion base len ∗ anyHeap :=
  fun h hh => ⟨h, Heap.empty, Heap.disjoint_empty h, (Heap.union_empty h).symm, hh, trivial⟩

/-- **The weak form of `AvoidRW.of_noRO`**: the kept part may hold read-only cells, as long as they lie in a
room the lent heap keeps off. -/
theorem AvoidRW.of_roInside {h₁ : Heap} {base : BitVec 64} {len : Nat} {Q : SepProp}
    (hQ : ROInside base len Q) (hoff : ∀ a, InRegion base len a → h₁.phys a = none) :
    AvoidRW h₁ Q := by
  intro hg hgh hd a b ha
  rcases disj_of_ro hd (roImage_of_rw ha) with h2 | h2
  · exact h2
  · exact absurd (hoff a (hQ hg hgh a b h2)) (by rw [ha]; simp)

/-! ## `Lend.core` with the room -/

/-- `Lend.FrameBack` with the kept part's read-only cells allowed inside `[base, base + len)`. -/
def FrameBackR (base : BitVec 64) (len : Nat) (Own R R'' : SepProp) : Prop :=
  (∀ (m : Mem 64) (X : SepProp), (m ⊨ X ∗ R'') → m ⊨ X ∗ R) ∧
  (∀ (m : Mem 64) (Q' : SepProp), ROInside base len Q' → (m ⊨ Q' ∗ R'') → m ⊨ (Own ∗ Q') ∗ R)

/-- `Lend.lendFrame` for `FrameBackR`. -/
def lendFrameR (base : BitVec 64) (len : Nat) (Own R : SepProp) : SepProp :=
  ∃∗ F : {F : SepProp // FrameBackR base len Own R F}, F.val

theorem core_room {Own Lent Q R : SepProp} {base : BitVec 64} {len : Nat} {m0 : Mem 64}
    (hlend : Lends Own Lent) (hQroom : Q ⊢ memRegion base len ∗ anyHeap) (h0 : m0 ⊨ (Own ∗ Q) ∗ R) :
    ∃ R'' : SepProp, (m0 ⊨ (Lent ∗ Q) ∗ R'') ∧
      (∀ (m : Mem 64) (X : SepProp), (m ⊨ X ∗ R'') → m ⊨ X ∗ R) ∧
      (∀ (m : Mem 64) (Q' : SepProp), ROInside base len Q' →
        (m ⊨ Q' ∗ R'') → m ⊨ (Own ∗ Q') ∗ R) := by
  rw [sepConj_assoc] at h0
  obtain ⟨ho, hOwn, h1⟩ := sat_narrow h0
  have hooff : ∀ a, InRegion base len a → ho.phys a = none := by
    intro a hin
    obtain ⟨hQR, hd, hQRh, _⟩ := sat_exactly_sepConj_iff.mp h1
    obtain ⟨b, hb⟩ := memRegion_phys_rw (room_of_left (B := R) hQroom _ hQRh) hin
    rcases hd.1 a with h2 | h2 | ⟨c, hc1, hc2⟩
    · exact h2
    · rw [hb] at h2; exact absurd h2 (by simp)
    · rw [hb] at hc2; exact absurd hc2 (by simp)
  obtain ⟨h₁, h₂, hd12, rfl, hp, hl, hLent, hsub⟩ := hlend ho hOwn
  have h1off : ∀ a, InRegion base len a → h₁.phys a = none := by
    intro a hin
    have hu := hooff a hin
    simp only [Heap.union_phys] at hu
    cases hh : h₁.phys a with
    | none => rfl
    | some c => rw [hh, Option.some_or] at hu; exact absurd hu (by simp)
  have h2 : m0 ⊨ exactly h₁ ∗ (exactly h₂ ∗ (Q ∗ R)) := by
    have := Satisfies.mono (sepConj_mono_left (exactly_union_split hd12)) h1
    rwa [sepConj_assoc] at this
  have h3 : m0 ⊨ exactly h₁ ∗ (exactly h₂ ∗ (Q ∗ restrictRW h₁ R)) := by
    have := sat_restrict h2
    refine Satisfies.mono (sepConj_mono_right ?_) this
    refine entails_trans (restrictRW_sepConj h₁ _ _) (sepConj_mono (restrictRW_le _ _) ?_)
    exact entails_trans (restrictRW_sepConj h₁ _ _) (sepConj_mono_left (restrictRW_le _ _))
  have h4 := sat_toRO hp h3
  have hro : ∀ a c, (roImage h₁).phys a = some c → ∃ b, c = .ro b := fun _ _ hc => roImage_cells_ro hp hc
  have h5 := Satisfies.mono (sepConj_mono_left (exactly_dup hro hsub)) h4
  refine ⟨exactly (roImage h₁) ∗ (exactly h₂ ∗ restrictRW h₁ R), ?_, ?_, ?_⟩
  · have e : ((exactly hl ∗ exactly (roImage h₁)) ∗ (exactly h₂ ∗ (Q ∗ restrictRW h₁ R))) =
        ((exactly hl ∗ Q) ∗ (exactly (roImage h₁) ∗ (exactly h₂ ∗ restrictRW h₁ R))) := by
      rw [sepConj_assoc (exactly hl) (exactly (roImage h₁)), sepConj_assoc (exactly hl) Q,
        sepConj_left_comm (exactly h₂) Q, sepConj_left_comm (exactly (roImage h₁)) Q]
    rw [e] at h5
    exact Satisfies.mono (sepConj_mono_left (sepConj_mono_left (exactly_le hLent))) h5
  · intro m X hm
    have := Satisfies.drop_mid (Satisfies.drop_mid hm)
    exact Satisfies.mono (sepConj_mono_right (restrictRW_le _ _)) this
  · intro m Q' hroin hm
    rw [sepConj_left_comm] at hm
    have hav : AvoidRW h₁ (Q' ∗ (exactly h₂ ∗ restrictRW h₁ R)) :=
      AvoidRW.sepConj (AvoidRW.of_roInside hroin h1off)
        (AvoidRW.sepConj (AvoidRW.exactly fun _ _ ha => disj_none_of_rw hd12 ha) (AvoidRW.restrict _ _))
    have h6 := sat_regain hp hav hm
    rw [sepConj_left_comm Q' (exactly h₂), ← sepConj_assoc (exactly h₁) (exactly h₂)] at h6
    have h7 := Satisfies.mono (sepConj_mono_left (entails_trans exactly_union_join (exactly_le hOwn))) h6
    have h8 := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (restrictRW_le h₁ R))) h7
    rwa [← sepConj_assoc] at h8

/-- `Lend.core_frame` with the room: one frame for every memory. -/
theorem core_frame_room {Own Lent Q R : SepProp} {base : BitVec 64} {len : Nat}
    (hlend : Lends Own Lent) (hQroom : Q ⊢ memRegion base len ∗ anyHeap) :
    (∀ m0 : Mem 64, (m0 ⊨ (Own ∗ Q) ∗ R) → m0 ⊨ (Lent ∗ Q) ∗ lendFrameR base len Own R) ∧
    (∀ (m : Mem 64) (X : SepProp), (m ⊨ X ∗ lendFrameR base len Own R) → m ⊨ X ∗ R) ∧
    (∀ (m : Mem 64) (Q' : SepProp), ROInside base len Q' →
      (m ⊨ Q' ∗ lendFrameR base len Own R) → m ⊨ (Own ∗ Q') ∗ R) := by
  have hopen : ∀ (m : Mem 64) (X : SepProp), (m ⊨ X ∗ lendFrameR base len Own R) →
      ∃ F : {F : SepProp // FrameBackR base len Own R F}, m ⊨ X ∗ F.val := by
    intro m X hm
    rw [lendFrameR, sepConj_sepExists] at hm
    obtain ⟨hh, ⟨F, hF⟩, hk⟩ := hm
    exact ⟨F, hh, hF, hk⟩
  refine ⟨fun m0 h0 => ?_, fun m X hm => ?_, fun m Q' hroin hm => ?_⟩
  · obtain ⟨R'', hstart, hdrop, hback⟩ := core_room hlend hQroom h0
    exact Satisfies.mono (sepConj_mono_right
      (sepExists_intro (P := fun F : {F : SepProp // FrameBackR base len Own R F} => F.val)
        ⟨R'', hdrop, hback⟩)) hstart
  · obtain ⟨F, hF⟩ := hopen m X hm
    exact F.2.1 m X hF
  · obtain ⟨F, hF⟩ := hopen m Q' hm
    exact F.2.2 m Q' hroin hF

theorem meets_lend_room [XHost] {α : Type} {c : Contract α} {d : Nat} {entry : Int64}
    (hc : c.Meets d entry)
    (Own Lent Q : α → MachineData → SepProp) (Q' : α → MachineData → MachineData → SepProp)
    (rbase : α → MachineData → BitVec 64) (rlen : α → MachineData → Nat)
    (hlend : ∀ x t, Lends (Own x t) (Lent x t))
    (hpre : ∀ x t, Lent x t ∗ Q x t ⊢ c.pre x t)
    (hpost : ∀ x t s, c.post x t s ⊢ Q' x t s ∗ anyHeap)
    (hroin : ∀ x t s, ROInside (rbase x t) (rlen x t) (Q' x t s))
    (hQroom : ∀ x t, Q x t ⊢ memRegion (rbase x t) (rlen x t) ∗ anyHeap) :
    (lendC c Own Q Q').Meets d entry := by
  intro x R ra t hcall hargs hacc hstk
  obtain ⟨hstart, hdrop, hback⟩ :=
    core_frame_room (Own := Own x t.noMem) (Lent := Lent x t.noMem) (Q := Q x t.noMem) (R := R)
      (base := rbase x t.noMem) (len := rlen x t.noMem) (hlend x t.noMem) (hQroom x t.noMem)
  let R'' := lendFrameR (rbase x t.noMem) (rlen x t.noMem) (Own x t.noMem) R
  obtain ⟨hal, hdf, hm⟩ := hcall
  have hcall' : Kraken.X64.SysV.Call d (Satisfies (c.pre x t.noMem ∗ R'')) ra t := by
    refine ⟨hal, hdf, ?_⟩
    refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h)
      (fun m0 h0 => ?_) h) hm
    exact Satisfies.mono (sepConj_mono_left (hpre x t.noMem)) (hstart m0 h0)
  refine eventually_weaken _ _ _ _ (fun st hout => ?_) (hc x R'' ra t hcall' hargs hacc hstk)
  rcases hout with ⟨hpc, ⟨hrsp, hdf', hsaved, hmem⟩, hkept, hres⟩ | ⟨hends, hend⟩
  · refine Or.inl ⟨hpc, ⟨hrsp, hdf', hsaved, ?_⟩, hkept, hres⟩
    refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h)
      (fun m h1 => ?_) h) hmem
    have h2 := Satisfies.mono (sepConj_mono_left (hpost x t.noMem st.data.noMem)) h1
    rw [sepConj_assoc] at h2
    exact hback m _ (hroin x t.noMem st.data.noMem) (Satisfies.drop_mid h2)
  · exact Or.inr ⟨hends, hdrop _ _ hend⟩

end X86WP.Heap

namespace ConLecheX86.Prove.F11

open X86WP.Heap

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
        ((hout v s rt' hφ.2.2.2.2.2.2.2.1 hφ.2.2.2.2.2.2.2.2).sepConj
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
      φ' ≤ y.φ → y.rt.toNat ≤ rt'.toNat → IbRoomOK y.rb rt' y.rl →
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
    obtain ⟨⟨hm, hres, hrep', hgeom, hacc', hext, hφ, hrt, hroom'⟩, hh1⟩ := hh1
    refine hret s' v σ' x' φ' rt' hm hres hrep' hgeom hacc' hext hφ hrt hroom' mm ⟨hh, ?_, hh2⟩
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

/-- `xcallIWLR hout hc with y Own Lent X (frame := f)`: a call to an `ibWC` F11 function with lending
whose post keeps read-only cells inside a room (`wpS_callIW_lendR`). -/
syntax "xcallIWLR " term:max term:max " with " term:max term:max term:max term:max
  " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallIWLR $hout $h with $y $o $l $x (frame := $f)) =>
    `(tactic| refine ConLecheX86.Prove.F11.wpS_callIW_lendR _ (F := ?$f:ident) $hout (by xtgt) $h $y $o $l $x
      ?hl ?hx ?hdup ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hw ?hacc ?hracc ?hxacc
      ?harea ?hal ?hdf ?hret ?hend)

end ConLecheX86.Prove.F11
