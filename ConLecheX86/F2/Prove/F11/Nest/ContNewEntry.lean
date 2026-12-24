import ConLecheX86.F2.Prove.F11.Nest.ContNewDefs
import ConLecheX86.F2.Prove.F11.Nest.ContKey
import ConLecheX86.Prove.F11.NestState.Freeze
import ConLecheX86.Prove.F11.RoomTile
import ConLecheX86.Prove.F11.NestN.NctxRoom
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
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
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.Nest.ContNew
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.ContNew

open ConLecheX86.F2.Prove.F11.Nest.PosFileCode
open_if_ns ConLecheX86.F2.Prove.F11.Nest
open ConLecheX86.Prove.F11.NestSt (DCArgs WSArgs AGArgs resB01 walkStackSig dsClosedSig acceptSig)
open ConLecheX86.F2.Prove.F11.NestSt (dsClosedC walkStackC acceptC closedM)

variable (T : TierI) [XHost]

open ConLecheX86.F2.Prove.F11.Nest.ContKey (wpS_ent wpS_open4 nsCells_intro end_any area_split8
  sepConj_pure_of_true bind_run)

namespace EntryAux

/-- **Opening a record at the front of the memory assertion**: its words and its facts into the context. -/
theorem wpS_open1 {α : Sort _} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {X F : SepProp} {φ : α → Prop} {C : α → SepProp} (hX : X ⊢ ∃∗ a, ⌜φ a⌝ ∗ C a)
    (h : ∀ a, φ a → wpS p Q E s (SepProp.Satisfies (C a ∗ F))) :
    wpS p Q E s (SepProp.Satisfies (X ∗ F)) := by
  refine wpS_conseq (fun m hm => SepProp.Satisfies.mono (sepConj_mono_left hX) hm) ?_
  intro m hm
  obtain ⟨hh, hh1, hk⟩ := hm
  rw [sepExists_sepConj] at hh1
  obtain ⟨a, ha⟩ := hh1
  dsimp only at ha
  rw [sepConj_assoc, pure_sepConj] at ha
  exact h a ha.1 m ⟨hh, ha.2, hk⟩

theorem wpS_dupF {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P X G : SepProp} (hx : ROPlain X) (hP : P ⊢ X ∗ G)
    (h : wpS p Q E s (SepProp.Satisfies (X ∗ (X ∗ G)))) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_ent (entails_trans hP (entails_trans (sepConj_mono_left (dupRO hx))
    (by rw [sepConj_assoc]; exact entails_refl _))) h

/-- A pure fact taken out of the front of the memory assertion. -/
theorem wpS_pureF {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} (h : φ → wpS p Q E s P.Satisfies) :
    wpS p Q E s (⌜φ⌝ ∗ P).Satisfies := by
  intro m ⟨hh, hp, hk⟩
  rw [pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

/-- The memory assertion reshaped so that `X` stands in front (the frame `G` is what `xent` leaves). -/
theorem wpS_front {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P X G : SepProp} (hP : P ⊢ X ∗ G)
    (h : wpS p Q E s (SepProp.Satisfies (X ∗ G))) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_ent hP h

theorem wpS_dupW {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P X Y G : SepProp} (hx : ROPlain X) (hw : X ⊢ Y) (hP : P ⊢ X ∗ G)
    (h : wpS p Q E s (SepProp.Satisfies (Y ∗ (X ∗ G)))) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_ent (entails_trans hP (entails_trans (sepConj_mono_left (dupW hx hw))
    (by rw [sepConj_assoc]; exact entails_refl _))) h

/-- The 104 bytes of the frame (four pushes and 72 slot bytes) taken off the top of the stack area. -/
theorem area_split104 {lo r : BitVec 64} (h : lo.toNat + 104 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - BitVec.ofNat 64 104) 104 ∗ memRegion lo ((r - 104#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 104) h]
  congr 2
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

/-- A pure fact of a callee's `out`, taken out of the call rule's memory. -/
theorem iat_pure_out {T : TierI} [XHost] {β : Type} {y : IArgs T β} {x' : KImg T.V} {φ' : Nat} {rt' r : BitVec 64}
    {X Z F : SepProp} {p : Prop} :
    IAt T y x' φ' rt' (X ∗ (⌜p⌝ ∗ Z)) r F = (⌜p⌝ ∗ IAt T y x' φ' rt' (X ∗ Z) r F) := by
  simp only [IAt, sepConj_assoc, sepConj_left_comm _ (⌜p⌝)]

/-- One of two read-only cells, picked by a case of the program: the other one dropped. -/
theorem wpS_pick2 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {a1 a2 v1 v2 a v : BitVec 64} {G : SepProp}
    (hc : (a = a1 ∧ v = v1) ∨ (a = a2 ∧ v = v2))
    (h : wpS p Q E s (SepProp.Satisfies ((a ↦₆₄ᵣ v) ∗ G))) :
    wpS p Q E s (SepProp.Satisfies (((a1 ↦₆₄ᵣ v1) ∗ (a2 ↦₆₄ᵣ v2)) ∗ G)) := by
  refine wpS_conseq (fun m hm => ?_) h
  rw [sepConj_assoc] at hm
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact SepProp.Satisfies.drop_mid hm
  · exact SepProp.Satisfies.drop_left hm

/-- The room's access facts at a higher top. -/
theorem racc_mono {S rt rt' rl : BitVec 64} (h : IbRoomAcc S rt rl) (h1 : rt.toNat ≤ rt'.toNat)
    (h2 : rt'.toNat ≤ rl.toNat) : IbRoomAcc S rt' rl := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.within ?_⟩
  have := rt.isLt; have := rt'.isLt
  rw [BitVec.toNat_sub]; lia

/-- A W_IB list made by a callee, frozen into the read-only view the next callee asks. -/
theorem wpS_freezeHs {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {L : BitVec 64} {hs : List Handle} {G : SepProp}
    (hlt : ∀ h ∈ hs, h < 2 ^ 32) (hrd : RdOK L (4 * hs.length))
    (h : wpS p Q E s (SepProp.Satisfies (HsRO L hs ∗ G))) :
    wpS p Q E s (SepProp.Satisfies (IbList L (hs.map (BitVec.ofNat 32)) ∗ G)) := by
  refine wpS_conseq (fun m hm => ?_) h
  have hm' := ConLecheX86.Prove.F11.NestSt.Freezes.sat (ConLecheX86.Prove.F11.NestSt.Freezes.words32 L _) hm
  refine SepProp.Satisfies.mono (sepConj_mono_left ?_) hm'
  have hmap : (hs.map (BitVec.ofNat 32)).map BitVec.toNat = hs := by
    rw [List.map_map]
    conv => rhs; rw [← List.map_id hs]
    refine List.map_congr_left (fun a ha => ?_)
    simp only [Function.comp, BitVec.toNat_ofNat, id]
    exact Nat.mod_eq_of_lt (hlt a ha)
  exact entails_trans (pure_intro (φ := (hs.map (BitVec.ofNat 32)).map BitVec.toNat = hs ∧
    RdOK L (4 * (hs.map (BitVec.ofNat 32)).length)) ⟨hmap, by rw [List.length_map]; exact hrd⟩)
    (sepExists_intro (P := fun vs => ⌜vs.map BitVec.toNat = hs ∧ RdOK L (4 * vs.length)⌝ ∗ (L ↦₃₂ᵣ* vs)) _)

omit [XHost] in
/-- A `do` step whose first part failed. -/
theorem bind_err {α β : Type} {y : RM α} {f : α → RM β} {σ : RState} {e}
    (h : y σ = .error e) : (y >>= f) σ = .error e := by
  have e' : (y >>= f) σ = (y σ) >>= (fun p => f p.1 p.2) := rfl
  rw [e', h]; rfl

omit [XHost] in
/-- **The group's length**: `nestGrowGroup` adds one member per container it is handed. -/
theorem gg_len {mode : ConLeche.CheckMode} {fe : EnvV} {ctx : NestCtx} {hi : Nat} {us : Handle}
    {ds : List Handle} : ∀ (cs : List Handle) (grp : List (Handle × Handle)) (σ σ' : RState)
      (r : List (Handle × Handle)),
      @nestGrowGroupF2 RState T.I mode fe ctx hi us ds cs grp σ = .ok (r, σ') → r.length = cs.length + grp.length
  | [], grp, σ, σ', r, h => by
    have h' : (Except.ok (grp, σ) : Except _ _) = Except.ok (r, σ') := h
    cases h'
    simp
  | c :: cs, grp, σ, σ', r, h => by
    change (@nestInstTypeF2 RState T.I mode fe ctx hi ⟨c, us, ds⟩ >>= fun x => match x with
      | (_, cty) => @nestGrowGroupF2 RState T.I mode fe ctx hi us ds cs (grp ++ [(c, cty)])) σ = _ at h
    cases hq : @nestInstTypeF2 RState T.I mode fe ctx hi ⟨c, us, ds⟩ σ with
    | error e => rw [bind_err hq] at h; cases h
    | ok q =>
      obtain ⟨⟨q1, q2⟩, σ1⟩ := q
      rw [bind_run hq] at h
      have := gg_len cs (grp ++ [(c, q2)]) σ1 σ' r h
      simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
      lia

omit [XHost] in
theorem liveE_ext {st st' : Store} {h : Handle} (hx : st.Ext st') (hl : LiveE st h) : LiveE st' h := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (show (st.viewE? h).isSome = true from hl)
  show (st'.viewE? h).isSome = true
  rw [hx.viewE? hv]
  rfl

omit [XHost] in
theorem lsLen_ext {st st' : Store} {h : Handle} (hx : st.Ext st') (hl : (st.lsLen? h).isSome) :
    (st'.lsLen? h).isSome := by
  simp only [Store.lsLen?] at hl ⊢
  cases hv : st.viewLs? h with
  | none => rw [hv] at hl; simp at hl
  | some v => rw [hx.viewLs? hv]; rfl

omit [XHost] in
theorem zx_toNat (v : BitVec 32) : (BitVec.setWidth 64 v).toNat = v.toNat := by
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by have := v.isLt; lia)

omit [XHost] in
theorem igeomT {a b c : KImg T.V} (h1 : IGeom T a b) (h2 : IGeom T b c) : IGeom T a c :=
  ⟨h1.1.trans h2.1, T.V.tGeom_trans h1.2.1 h2.2.1, h2.2.2.1.trans h1.2.2.1, T.V.keptGeom_trans h1.2.2.2.1 h2.2.2.2.1, T.V.envG_trans h1.2.2.2.2 h2.2.2.2.2⟩

/-- A word list made by a callee, frozen. -/
theorem wpS_freezeW64 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {a : BitVec 64} {ws : List (BitVec 64)} {G : SepProp}
    (h : wpS p Q E s (SepProp.Satisfies ((a ↦₆₄ᵣ* ws) ∗ G))) :
    wpS p Q E s (SepProp.Satisfies ((a ↦₆₄* ws) ∗ G)) :=
  wpS_conseq (fun _ hm => ConLecheX86.Prove.F11.NestSt.sat_freezeWords64 hm) h

/-- **The room's span at the end of the entry**: the bytes the three callees
added to the room, in address order -- `ib_nest_walk_stack`'s span `[a, b)`, `ib_nest_frame_mates`' list block
(`ListOut`: `[b, L)`, the mates read-only, `[L + 4 |mates|, c)`) and `ib_nest_grow_group`'s GRP block (`GrpOut`:
`[c, G)`, a read-only copy of the GRP's words, `[G + 8 (n + 1), d)`) -- are the room bytes `[a, d)`. -/
theorem entry_span (a b L c G d : BitVec 64) (mates : List Handle) (n : Nat) (ws : List (BitVec 64))
    (hab : a.toNat ≤ b.toNat) (hbL : b.toNat ≤ L.toNat) (hLc : L.toNat + 4 * mates.length ≤ c.toNat)
    (hcG : c.toNat ≤ G.toNat) (hGd : G.toNat + 8 * (n + 1) ≤ d.toNat) (hws : ws.length = n) :
    memRegion a (b.toNat - a.toNat) ∗ memRegion b (L.toNat - b.toNat) ∗ HsRO L mates ∗
      memRegion (L + BitVec.ofNat 64 (4 * mates.length)) (c.toNat - (L.toNat + 4 * mates.length)) ∗
      memRegion c (G.toNat - c.toNat) ∗
      ((G ↦₆₄ᵣ BitVec.ofNat 64 n) ∗ ((G + 8#64) ↦₆₄ᵣ* ws)) ∗
      memRegion (G + BitVec.ofNat 64 (8 * (n + 1))) (d.toNat - (G.toNat + 8 * (n + 1))) ⊢
    RoomBytes a (d.toNat - a.toNat) := by
  have hd := d.isLt
  have hPn : (L + BitVec.ofNat 64 (4 * mates.length)).toNat = L.toNat + 4 * mates.length := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia : 4 * mates.length < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by lia)
  have hQn : (G + BitVec.ofNat 64 (8 * (n + 1))).toNat = G.toNat + 8 * (n + 1) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia : 8 * (n + 1) < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by lia)
  have hC : HsRO L mates ⊢
      RoomBytes L ((L + BitVec.ofNat 64 (4 * mates.length)).toNat - L.toNat) := by
    unfold HsRO
    refine Entails.sepExists_elim fun vs => Entails.pure_left fun hv => ?_
    have hl : vs.length = mates.length := by rw [← hv.1, List.length_map]
    rw [hPn, show L.toNat + 4 * mates.length - L.toNat = 4 * vs.length by lia]
    exact ConLecheX86.Prove.F11.NestN.NctxRet.roomBytes_of_words32RO vs L (by lia)
  have hD : memRegion (L + BitVec.ofNat 64 (4 * mates.length)) (c.toNat - (L.toNat + 4 * mates.length)) ⊢
      RoomBytes (L + BitVec.ofNat 64 (4 * mates.length))
        (c.toNat - (L + BitVec.ofNat 64 (4 * mates.length)).toNat) := by
    rw [hPn]; exact memRegion_entails_roomBytes _ _
  have hF : ((G ↦₆₄ᵣ BitVec.ofNat 64 n) ∗ ((G + 8#64) ↦₆₄ᵣ* ws)) ⊢
      RoomBytes G ((G + BitVec.ofNat 64 (8 * (n + 1))).toNat - G.toNat) := by
    rw [← pointsToWords64RO_cons]
    exact roomBytes_of_words64RO_span G _ _ (by rw [hQn, List.length_cons, hws]; lia)
      (by rw [List.length_cons, hws]; lia)
  have hH : memRegion (G + BitVec.ofNat 64 (8 * (n + 1))) (d.toNat - (G.toNat + 8 * (n + 1))) ⊢
      RoomBytes (G + BitVec.ofNat 64 (8 * (n + 1))) (d.toNat - (G + BitVec.ofNat 64 (8 * (n + 1))).toNat) := by
    rw [hQn]; exact memRegion_entails_roomBytes _ _
  refine entails_trans (sepConj_mono (memRegion_entails_roomBytes _ _) (sepConj_mono
    (memRegion_entails_roomBytes _ _) (sepConj_mono hC (sepConj_mono hD (sepConj_mono
      (memRegion_entails_roomBytes _ _) (sepConj_mono hF hH)))))) ?_
  have E1 := roomBytes_seq (a := G) (b := G + BitVec.ofNat 64 (8 * (n + 1))) (c := d) (by lia) (by lia)
  have E2 := entails_trans (sepConj_mono_right E1) (roomBytes_seq (a := c) (b := G) (c := d) hcG (by lia))
  have E3 := entails_trans (sepConj_mono_right E2)
    (roomBytes_seq (a := L + BitVec.ofNat 64 (4 * mates.length)) (b := c) (c := d) (by lia) (by lia))
  have E4 := entails_trans (sepConj_mono_right E3)
    (roomBytes_seq (a := L) (b := L + BitVec.ofNat 64 (4 * mates.length)) (c := d) (by lia) (by lia))
  have E5 := entails_trans (sepConj_mono_right E4) (roomBytes_seq (a := b) (b := L) (c := d) hbL (by lia))
  exact entails_trans (sepConj_mono_right E5) (roomBytes_seq (a := a) (b := b) (c := d) hab (by lia))

/-- What a cut keeps of the memory: the rest dropped. -/
theorem sat_keep {m : DataMem} {P X G : SepProp} (hP : P ⊢ X ∗ G) (hm : m ⊨ P) : m ⊨ X := by
  have h1 := SepProp.Satisfies.mono hP hm
  rw [sepConj_comm] at h1
  exact SepProp.Satisfies.drop_left h1

omit [XHost] in
theorem ce_r14 (s : MachineData) (ra : Int64) : (callEntry s ra).noMem.regs.r14 = s.regs.r14 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

omit [XHost] in
theorem ce_r14' (s : MachineData) (ra : Int64) : (callEntry s ra).regs.r14 = s.regs.r14 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

omit [XHost] in
theorem ce_rdi' (s : MachineData) (ra : Int64) : (callEntry s ra).regs.rdi = s.regs.rdi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

/-- The callee's return cell given back to the area below the frame. -/
theorem area_join112 {lo r : BitVec 64} (h : lo.toNat + 8 ≤ (r - 104#64).toNat) :
    memRegion lo ((r - 104#64).toNat - lo.toNat) =
      memRegion (r - 112#64) 8 ∗ memRegion lo ((r - 112#64).toNat - lo.toNat) := by
  rw [area_split8 (lo := lo) (r := r - 104#64) h,
    show r - 104#64 - BitVec.ofNat 64 8 = r - 112#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

theorem true_sepConj (P : SepProp) : (⌜True⌝ ∗ P) = P := pure_sepConj_of_true trivial P

omit [XHost] in
theorem liveL_ext {st st' : Store} {h : Handle} (hx : st.Ext st') (hl : Leaf.LiveL st h) : Leaf.LiveL st' h := by
  unfold Leaf.LiveL at *
  cases hv : st.viewL? h with
  | none => rw [hv] at hl; cases hl
  | some v => rw [Store.Ext.viewL? hx hv]; rfl

end EntryAux

open EntryAux

def fmKSig (nd : Nat) : ISig ConLecheX86.F2.Prove.F11.Nest.NC (List Handle) :=
  { ConLecheX86.F2.Prove.F11.Nest.fmSig nd with
    res := fun v σ' s => s.regs.rdx.toBitVec.toNat = v.length ∧ v.length < 2 ^ 32 ∧ ∀ c ∈ v, IsNameN σ'.store c }

/-- **`ib_nest_frame_mates` keeping the env image**, with m5's result. -/
def frameMatesKC (nd : Nat) : Contract (IArgs T ConLecheX86.F2.Prove.F11.Nest.NC) :=
  ibEC T (fmKSig nd) (fun x fe => @nestFrameMates RState T.I fe x.C) (fun _ => True)
    (fun a _ _ x' => x'.env = a.x.env)

def growGroupKC (mode : ConLeche.CheckMode) (nd : Nat) : Contract (IArgs T Nest.GG) :=
  ibEC T (Nest.ggSig nd) (fun x fe =>
    @nestGrowGroupF2 RState T.I mode fe x.ctx x.hi x.key.lvls x.key.ds x.mates [(x.key.cname, x.cty0)])
    (fun _ => True) (fun a _ _ x' => x'.env = a.x.env)

/-- An environment image for `Nest.NC`'s ghost `E`, which `fmSig` never reads. -/
def envImg0 : ConLecheX86.Prove.Env.EnvImg :=
  { eb := 0, ews := [], et := 0, off := [], ob := 0, ows := [], n := 0, mb := 0, mws := [], rb := 0, rws := [],
    rt := 0 }

/-- A give-up of `ib_nest_cont_new`. -/
theorem ncn_out_end {nd : Nat} {x : IArgs T NKA} {F : SepProp} {ra : Int64} {t st : MachineData} {pc : Int64}
    (ha : GiveUp pc) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ F) :
    (ncnC T nd).Outcome 0 x F ra t ⟨st, pc⟩ := by
  rw [ncnC]
  exact ConLecheX86.F2.Prove.F11.ibKWC.out_end (T := T) (sig := nkSig nd) (wpre := fun y => NsCells y.C y.ns)
    (m := fun y fe => @nestContNewF2 RState T.I y.mode fe y.ctx y.fuel y.prog y.kb y.key.cname y.key.lvls
      y.key.ds y.nPc y.cty y.ns) (w := nestW T (·.ns)) (a := x) ha h14 h15 hdf hkept hm

/-- A callee's give-up is `ib_nest_cont_new`'s. -/
theorem ncn_out_end_of {nd : Nat} {x : IArgs T NKA} {F : SepProp} {ra : Int64} {t t' st : MachineData}
    {pc : Int64} (h : GiveUpAt t' pc st) (h14 : t'.regs.r14 = t.regs.r14)
    (h15 : t'.regs.r15 = t.regs.r15) (hk : Kept t t') (hm : st.dmem ⊨ anyHeap ∗ F) :
    (ncnC T nd).Outcome 0 x F ra t ⟨st, pc⟩ := by
  rw [ncnC]
  exact ConLecheX86.F2.Prove.F11.ibKWC.out_end_of (T := T) (sig := nkSig nd) (wpre := fun y => NsCells y.C y.ns)
    (m := fun y fe => @nestContNewF2 RState T.I y.mode fe y.ctx y.fuel y.prog y.kb y.key.cname y.key.lvls
      y.key.ds y.nPc y.cty y.ns) (w := nestW T (·.ns)) (a := x) h h14 h15 hk hm

set_option maxHeartbeats 8000000 in
/-- **The entry region of `ib_nest_cont_new`**, under the hypotheses the module note names (`hndM`, `hndG`,
`hmode`, `hregt`), with the callees in their keep-env forms. -/
theorem r_entry_of {k : Nat} (hk : XInfixAt newCode k) (nd ndW ndM ndG : Nat) (mode : ConLeche.CheckMode)
    (hws : (ConLecheX86.F2.Prove.F11.NestSt.walkStackKC T).Meets 0 (Kraken.Labels.label! "ib_nest_walk_stack"))
    (hfm : (frameMatesKC T ndM).Meets 0 (Kraken.Labels.label! "ib_nest_frame_mates"))
    (hgg : (growGroupKC T mode ndG).Meets 0 (Kraken.Labels.label! "ib_nest_grow_group"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (x : IArgs T NKA) (R : SepProp) (ra : Int64) (t : MachineData)
    (hndM : ndM + 112 ≤ cStackSlack) (hndG : ndG + 112 ≤ cStackSlack) (hmode : x.a.mode = mode)
    (hregt : (nkSig nd).regs x.σ x.a t)
    : (cuts2 T nd x R ra t).Region ((ncnC T nd).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal0, ⟨⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hr8, hr9, hlive, hdsl, hcnN, hcn32, hlvs,
    hcty32, hhi0, hfvm, hsort⟩, hrep, htop, hslack, hneed, hroom⟩, hW⟩, ⟨hacc, hracc, hnsacc, harea⟩, hstk, hst⟩ := hpre
  have hrt : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
  have hSw : WrOK s.regs.r14.toBitVec 4096 := h14 ▸ hacc.1.1
  refine wpS_ent (P' := ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      FuelCell x.S x.φ ∗ TowerCell x.S false ∗ KCells T.V x.S x.B x.x ∗ IbRoom x.S x.rb x.rt x.rl ∗
      (NctxFix x.a.C x.a.ctx x.a.nh ∗ ProgRO x.a.P x.a.prog ∗ KeyPRO x.a.K x.a.key x.a.nPc) ∗
      NsCells x.a.C x.a.ns ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ R) ?_ ?_
  · simp only [ncnC, ibKWC, ibWC, ibC, nkSig, KnotWords, LimitCell, h14, hrt]
    xent
  xrun hk
  ·
    xend
    exact ncn_out_end T GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept (end_any hm (by xent))
  have hlt : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hlt
  have hrl := s.regs.rsp.toBitVec.isLt
  have hcs : cStackSlack = 331776 := rfl
  have h104 : x.lo.toNat + 104 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ : StackAt 104 s.regs.rsp.toBitVec := harea.guard h104
  have hb : (s.regs.rsp.toBitVec - 104#64).toNat = s.regs.rsp.toBitVec.toNat - 104 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hA112 : StackArea x.lo (s.regs.rsp.toBitVec - 104#64 - 8#64) := by
    rw [show s.regs.rsp.toBitVec - 104#64 - 8#64 = s.regs.rsp.toBitVec - BitVec.ofNat 64 112 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact harea.below (by lia)
  have hal16 : (s.regs.rsp.toBitVec - 104#64).toNat % 16 = 0 := by rw [hb]; lia
  refine wpS_front (X := memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 104) 104 ∗
      memRegion x.lo ((s.regs.rsp.toBitVec - 104#64).toNat - x.lo.toNat)) (by rw [area_split104 h104]; xent) ?_
  have hnsw : WrOK (s.regs.rdi.toBitVec + 88#64) 32 := by rw [hdi]; exact hnsacc
  have hnsr : RdOK (s.regs.rdi.toBitVec + 88#64) 32 := RdOK.of_wr hnsw
  refine wpS_front (X := NsCells s.regs.rdi.toBitVec x.a.ns) (by rw [hdi]; xent) ?_
  refine wpS_open4 (φ := fun _ _ _ nn => nn.toNat = x.a.ns.ctorNfs.size)
    (C := fun kh ah nh nn => ((s.regs.rdi.toBitVec + 88#64) ↦₆₄ kh) ∗
      ((s.regs.rdi.toBitVec + 96#64) ↦₆₄ ah) ∗
      ((s.regs.rdi.toBitVec + 104#64) ↦₆₄ nh) ∗ ((s.regs.rdi.toBitVec + 112#64) ↦₆₄ nn) ∗
      KChain kh x.a.ns.keys.toList.reverse ∗ KChain ah x.a.ns.active ∗
      NfsChain nh x.a.ns.ctorNfs.toList.reverse) (fun kh ah nh nn hnn => ?_)
  refine wpS_dupW (X := KeyPRO x.a.K x.a.key x.a.nPc) (roPlain_KeyPRO _ _ _) (KeyPRO.weaken _ _ _)
    (by xent) ?_
  refine wpS_dupF (X := KeyPRO s.regs.r8.toBitVec x.a.key x.a.nPc) (roPlain_KeyPRO _ _ _)
    (by rw [hr8]; xent) ?_
  refine wpS_open1 (entails_refl _) (fun kw hkw => ?_)
  obtain ⟨⟨hkwl, hkcn, hklv, hknd, hkrd⟩, hknpc⟩ := hkw
  obtain ⟨w0, w1, w2, rfl⟩ : ∃ a b c, kw = [a, b, c] := by
    match kw, hkwl with
    | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
  refine wpS_dupF (X := NctxFix s.regs.rdi.toBitVec x.a.ctx x.a.nh) (roPlain_NctxFix _ _ _)
    (by rw [hdi]; xent) ?_
  refine wpS_open1 (entails_refl _) (fun cw hcw => ?_)
  obtain ⟨hcwl, hcnm, hcnp, hcpl, hcni, hcfl, hchl, hclps, hcsort, hclv, hcbd, hc10, hcrd⟩ := hcw
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, rfl⟩ :
      ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10, cw = [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] := by
    match cw, hcwl with
    | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10], _ => exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, rfl⟩
  refine wpS_dupF (X := ProgRO s.regs.rdx.toBitVec x.a.prog) (roPlain_ProgRO _ _)
    (by rw [hdx]; xent) ?_
  refine wpS_open1 (entails_refl _) (fun pw hpw => ?_)
  obtain ⟨hpwl, hprd⟩ := hpw
  simp only [pointsToWords64RO_cons, pointsToWords64RO_nil]
  xrun hk
  xcallIE hws with (⟨x.S, x.B, x.fe, x.x, x.σ, x.φ, x.lo, x.lim, x.rb, x.rt, x.rl,
      ⟨x.a.C, x.a.ctx, x.a.nh, x.a.P, x.a.prog, x.a.K, x.a.key⟩⟩ : IArgs T WSArgs) (frame := F1)
  case hmem =>
    simp only [IAt, walkStackSig, WSArgs.cells, KnotWords, LimitCell, h14, hdi]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨hdi, hdx, hr8, hst.ds⟩
  case hxargs => trivial
  case hrep => exact hrep
  case htop => exact htop
  case hlo => exact hslack
  case hneed =>
    show x.lo.toNat + 0 + 8 ≤ (s.regs.rsp.toBitVec - 104#64).toNat
    lia
  case hroom => exact hroom
  case hacc => exact hacc
  case hracc => exact hracc
  case hxacc => trivial
  case harea => exact hA112
  case hal => exact hal16
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ncn_out_end_of T hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept (end_any hm' (by xent))))
  case hret =>
    intro s1 wp σa x1 φa rta hmod1 hres1 hrep1 hgeo1 hacc1 hext1 hφ1 hext1_pk hrt1 hroom1 henv1
    have henv1' : x1.env = x.x.env := henv1
    simp only [walkStackSig, WSArgs.cells] at hmod1 ⊢
    rw [iat_pure_out]
    refine wpS_pureF (fun hw1 => ?_)
    have hw1' : (wp = [] ∧ s1.regs.rax.toBitVec = x.a.C + 80#64) ∨
        (wp = x.a.prog ∧ s1.regs.rax.toBitVec = x.a.P) := hw1
    simp only [IAt]
    rw [← hdi]
    obtain ⟨wv, hwv, hpk⟩ : ∃ wv : BitVec 64, wv.toNat = wp.length ∧
        ((s1.regs.rax.toBitVec = s.regs.rdi.toBitVec + 80#64 ∧ wv = c10) ∨
          (s1.regs.rax.toBitVec = s.regs.rdx.toBitVec ∧ wv = pw)) := by
      rcases hw1' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h10 : c10 = 0#64 := hc10
        exact ⟨c10, by rw [h1, h10]; rfl, Or.inl ⟨by rw [h2, hdi], rfl⟩⟩
      · exact ⟨pw, by rw [h1]; exact hpwl, Or.inr ⟨by rw [h2, hdx], rfl⟩⟩
    refine wpS_front (X := ((s.regs.rdi.toBitVec + 80#64) ↦₆₄ᵣ c10) ∗ (s.regs.rdx.toBitVec ↦₆₄ᵣ pw))
      (by xent) ?_
    refine wpS_pick2 hpk ?_
    xrun hk
    xcallIE hfm with (⟨x.S, x.B, x.fe, x1, σa, φa, x.lo, x.lim, x.rb, rta, x.rl, ⟨x.a.key.cname, envImg0⟩⟩ :
        IArgs T ConLecheX86.F2.Prove.F11.Nest.NC) (frame := F2)
    case hmem =>
      simp only [IAt, fmKSig, ConLecheX86.F2.Prove.F11.Nest.fmSig]
      xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs =>
      refine ⟨?_, IsNameN.ext hext1 hst.cname⟩
      show (BitVec.setWidth 64 (BitVec.setWidth 32 w0)).toNat = x.a.key.cname
      rw [← hkcn, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (BitVec.setWidth 32 w0).isLt; lia)]
      rfl
    case hxargs => trivial
    case hrep => exact hrep1
    case htop => exact Nat.le_trans hφ1 htop
    case hlo => exact hslack
    case hneed =>
      show x.lo.toNat + ndM + 8 ≤ (s.regs.rsp.toBitVec - 104#64).toNat
      lia
    case hroom => exact hroom1
    case hacc => exact hacc1
    case hracc => exact racc_mono hracc hrt1 hroom1.le2
    case hxacc => trivial
    case harea => exact hA112
    case hal => exact hal16
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ncn_out_end_of T hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
        (end_any hm' (by xent))))
    case hret =>
      intro s2 mates σb x2 φb rtb hmod2 hres2 hrep2 hgeo2 hacc2 hext2 hφ2 hext2_pk hrt2 hroom2 henv2
      have henv2' : x2.env = x1.env := henv2
      simp only [fmKSig, ConLecheX86.F2.Prove.F11.Nest.fmSig, ConLecheX86.F2.Prove.F11.Nest.FM.out, ListOut] at hres2 hmod2 ⊢
      rw [iat_pure_out]
      refine wpS_pureF (fun hlo2 => ?_)
      obtain ⟨hL1, hL2, hL3⟩ := hlo2
      simp only [afterCall] at hL1 hL2 hres2 ⊢
      have hrt1' : x.rt.toNat ≤ rta.toNat := hrt1
      have hrt2' : rta.toNat ≤ rtb.toNat := hrt2
      have hrb2 : rtb.toNat ≤ x.rl.toNat := hroom2.le2
      have hrdL : RdOK s2.regs.rax.toBitVec (4 * mates.length) := by
        refine RdOK.within_wr hracc.2.2.2 ?_
        have := s2.regs.rax.toBitVec.isLt; have := x.rt.isLt
        rw [BitVec.toNat_sub]; lia
      simp only [IAt]
      refine wpS_front (X := IbList s2.regs.rax.toBitVec (List.map (BitVec.ofNat 32) mates)) (by xent) ?_
      refine wpS_freezeHs hL3 hrdL ?_
      have hwrd : RdOK s1.regs.rax.toBitVec 8 := by
        rcases hpk with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h]; exact RdOK.within hcrd (by rw [X86WP.bv_add_sub_cancel_left]; decide)
        · rw [h]; exact hprd
      have hwpl : wp.length ≤ x.a.prog.length := by
        rcases hw1' with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> simp
      have hhi : x.a.ctx.hiAt wp.length < 2 ^ 64 := by
        have := hst.hi; unfold NestCtx.hiAt at this ⊢; lia
      have hn0 : (BitVec.setWidth 32 c0).toNat = x.a.ctx.names.length := hcnm
      have hp0 : (BitVec.setWidth 32 (c0 >>> 32)).toNat = x.a.ctx.nP := hcnp
      have hsum : (wv + (BitVec.setWidth 64 (BitVec.setWidth 32 c0) +
          BitVec.setWidth 64 (BitVec.setWidth 32 (c0 >>> 32)))).toNat = x.a.ctx.hiAt wp.length := by
        rw [BitVec.toNat_add, BitVec.toNat_add, zx_toNat, zx_toNat, hn0, hp0, hwv]
        unfold NestCtx.hiAt at hhi ⊢; lia
      have hmt : mates.length < 2 ^ 32 ∧ ∀ c ∈ mates, IsNameN σb.store c := hres2.2
      xrun hk
      xcallIE hgg with (⟨x.S, x.B, x.fe, x2, σb, φb, x.lo, x.lim, x.rb, rtb, x.rl,
          ⟨x.a.C, x.a.ctx, x.a.nh, x.a.ctx.hiAt wp.length, x.a.K, x.a.key, s2.regs.rax.toBitVec, mates,
            x.a.cty⟩⟩ : IArgs T Nest.GG) (frame := F3)
      case hmem =>
        simp only [IAt, Nest.ggSig, hdi]
        xent
      case h14 => exact h14
      case h15 => exact h15
      case hregs =>
        exact ⟨hdi, hsum, hhi, hr8, rfl, hres2.1, hmt.1, hr9, hst.cty32, hst.cname32, hmt.2,
          lsLen_ext hext2 (lsLen_ext hext1 hst.lvls), fun d hd => liveE_ext hext2 (liveE_ext hext1 (hst.ds d hd)),
          liveL_ext hext2 (liveL_ext hext1 hsort), liveE_ext hext2 (liveE_ext hext1 hlive)⟩
      case hxargs => trivial
      case hrep => exact hrep2
      case htop => exact Nat.le_trans hφ2 (Nat.le_trans hφ1 htop)
      case hlo => exact hslack
      case hneed =>
        show x.lo.toNat + ndG + 8 ≤ (s.regs.rsp.toBitVec - 104#64).toNat
        lia
      case hroom => exact hroom2
      case hacc => exact hacc2
      case hracc => exact racc_mono hracc (Nat.le_trans hrt1' hrt2') hrb2
      case hxacc => trivial
      case harea => exact hA112
      case hal => exact hal16
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ncn_out_end_of T hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
          (end_any hm' (by xent))))
      case hret =>
        intro s3 grp σ1 x3 φ3 rtc hmod3 hres3 hrep3 hgeo3 hacc3 hext3 hφ3 hext3_pk hrt3 hroom3 henv3
        have henv3' : x3.env = x2.env := henv3
        have hglv : ∀ g ∈ grp, LiveE σ1.store g.2 := hres3
        simp only [Nest.ggSig] at hmod3 ⊢
        simp only [afterCall]
        simp only [IAt]
        rw [← hdi]
        refine wpS_front (X := GrpOut rtb rtc s3.regs.rax.toBitVec grp) (by xent) ?_
        refine wpS_open1 (entails_refl _) (fun ws hws => ?_)
        obtain ⟨hwsl, hwsv, hG1, hG2⟩ := hws
        have hrt3' : rtb.toNat ≤ rtc.toNat := hrt3
        have hrc3 : rtc.toNat ≤ x.rl.toNat := hroom3.le2
        have hGrd : RdOK s3.regs.rax.toBitVec (8 * (grp.length + 1)) := by
          refine RdOK.within_wr hracc.2.2.2 ?_
          have := s3.regs.rax.toBitVec.isLt; have := x.rt.isLt
          rw [BitVec.toNat_sub]; lia
        have hG64 : 8 * (grp.length + 1) ≤ 2 ^ 64 := by have := rtc.isLt; lia
        refine wpS_front (X := s3.regs.rax.toBitVec ↦₆₄* (BitVec.ofNat 64 grp.length :: ws)) (by xent) ?_
        refine wpS_freezeW64 ?_
        rw [pointsToWords64RO_cons]
        refine wpS_dupW (X := (s3.regs.rax.toBitVec ↦₆₄ᵣ BitVec.ofNat 64 grp.length) ∗
            ((s3.regs.rax.toBitVec + 8#64) ↦₆₄ᵣ* ws)) (Y := GrpRO s3.regs.rax.toBitVec grp)
          ((ROPlain.pointsTo64RO _ _).sepConj (ROPlain.pointsToWords64RO _ _)) ?_ (by xent) ?_
        · unfold GrpRO
          refine entails_trans ?_ (sepExists_intro ws)
          refine pure_intro ?_
          exact ⟨hwsl, hwsv, hGrd, hG64⟩
        have hGrd8 : RdOK s3.regs.rax.toBitVec 8 :=
          RdOK.within hGrd (by rw [BitVec.sub_self]; simp only [BitVec.toNat_zero]; lia)
        have hglen : grp.length = mates.length + 1 := by
          have := gg_len T mates [(x.a.key.cname, x.a.cty)] σb σ1 grp hmod3
          simpa using this
        have hrdi : (BitVec.ofNat 64 grp.length * 32#64).toNat = 32 * grp.length := by
          rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
          have := hmt.1
          rw [Nat.mod_eq_of_lt (by lia : grp.length < 2 ^ 64)]
          lia
        have hr8g : round8 (32 * grp.length) = 32 * grp.length := by unfold round8; lia
        have h8' : x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 104#64).toNat := by lia
        xrun hk
        xcallHe hal with (⟨x.rb, rtc, x.rl⟩ : AllocArgs) (frame := F4)
        case hd => decide
        case hmem =>
          simp only [ibAllocC, ce_r14', memRegion_zero, emp_sepConj]
          rw [h14, area_split8 h8']
          xnormt
          xent
        case hal => exact hal16
        case hdf => first | rfl | exact hdf
        case hargs => exact hroom3
        case hacc =>
          show IbRoomAcc (callEntry _ 0).noMem.regs.r14.toBitVec rtc x.rl
          rw [ce_r14]
          show IbRoomAcc s.regs.r14.toBitVec rtc x.rl
          rw [h14]
          exact racc_mono hracc (Nat.le_trans (Nat.le_trans hrt1' hrt2') hrt3') hrc3
        case hstk =>
          show StackAt 0 (s.regs.rsp.toBitVec - 104#64 - 8#64)
          exact StackArea.guard (slack := 0) hA112 (by have := hA112.1; lia)
        case hend =>
          intro ra' a' s' hg hm'
          refine Runs.done (Or.inl (ncn_out_end_of T hg ?_ ?_ hkept (end_any hm' (by xent))))
          · rw [ce_r14]; exact hsaved.2.2.2.2.1
          · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
        case hret =>
          intro s4 hres4
          have hrax4 : s4.regs.rax.toBitVec = rtc := hres4.1
          simp only [ibAllocC, ce_r14', ce_rdi', memRegion_zero, emp_sepConj]
          simp only [sepConj_assoc]
          simp only [sepConj_pure_left_comm]
          refine wpS_pureF fun hpa => ?_
          obtain ⟨hle, _⟩ := hpa
          rw [hrdi] at hle
          rw [hrdi, hr8g, h14]
          xnormt
          refine wpS_dupF (X := KChain ah x.a.ns.active) (roPlain_KChain _ _) (by xent) ?_
          refine wpS_front (X := ((s.regs.rdi.toBitVec + 88#64) ↦₆₄ kh) ∗ ((s.regs.rdi.toBitVec + 96#64) ↦₆₄ ah) ∗
              ((s.regs.rdi.toBitVec + 104#64) ↦₆₄ nh) ∗ ((s.regs.rdi.toBitVec + 112#64) ↦₆₄ nn) ∗
              KChain kh x.a.ns.keys.toList.reverse ∗ KChain ah x.a.ns.active ∗
              NfsChain nh x.a.ns.ctorNfs.toList.reverse) (by xent) ?_
          refine wpS_ent (sepConj_mono_left (nsCells_intro hnn)) ?_
          xrun hk
          ·
            exfalso
            have hz : BitVec.ofNat 64 grp.length = 0#64 := by assumption
            have := congrArg BitVec.toNat hz
            simp only [BitVec.toNat_ofNat] at this
            have := hmt.1
            lia
          have hlenpos : 0 < grp.length := by lia
          have hrb3 : x.rb.toNat ≤ rtc.toNat := hroom3.le1
          have hal3 : rtc.toNat % 8 = 0 := hroom3.al_top
          have hrcl := x.rl.isLt
          have hrt1n : (rtc + BitVec.ofNat 64 (32 * grp.length)).toNat = rtc.toNat + 32 * grp.length := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia : 32 * grp.length < 2 ^ 64)]
            exact Nat.mod_eq_of_lt (by lia)
          have hroomM : IbRoomOK x.rb (rtc + BitVec.ofNat 64 (32 * grp.length)) x.rl :=
            ⟨by lia, by lia, by rw [hrt1n]; lia, hroom.al_lim⟩
          have hφ3' : φ3 ≤ x.φ := Nat.le_trans hφ3 (Nat.le_trans hφ2 hφ1)
          have hsumv : BitVec.ofNat 64 (x.a.ctx.hiAt wp.length) = wv + (BitVec.setWidth 64 (BitVec.setWidth 32 c0) +
              BitVec.setWidth 64 (BitVec.setWidth 32 (c0 >>> 32))) := by
            apply BitVec.eq_of_toNat_eq
            rw [hsum, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
          have hsiv : BitVec.ofNat 64 x.a.fuel = s.regs.rsi.toBitVec := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_ofNat, ← hsi, Nat.mod_eq_of_lt s.regs.rsi.toBitVec.isLt]
          have hcxv : BitVec.ofNat 64 x.a.kb = s.regs.rcx.toBitVec := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_ofNat, ← hcx, Nat.mod_eq_of_lt s.regs.rcx.toBitVec.isLt]
          have hr9v : BitVec.ofNat 64 x.a.cty = s.regs.r9.toBitVec := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_ofNat, ← hr9, Nat.mod_eq_of_lt s.regs.r9.toBitVec.isLt]
          xcut (.cell ⟨wp, mates, grp, σa, σb, σ1, x3, φ3, rtc + BitVec.ofNat 64 (32 * grp.length),
            s3.regs.rax.toBitVec, s1.regs.rax.toBitVec, rtc, ah⟩ grp.length)
          · refine ⟨?_, ?_, ?_, hlenpos, Nat.le_refl _, ?_, ?_, ?_, rfl⟩
            · unfold MidRegs
              exact ⟨by rw [hrt], by rw [hrt], hdi, hr8, hrax4, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2,
                by first | rfl | exact hdf, hkept⟩
            · refine ⟨hmod1, hmod2, ?_, hrep3, igeomT T hgeo1 (igeomT T hgeo2 hgeo3), hacc3,
                hext1.trans (hext2.trans hext3), hφ3', (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 (hext2.trans hext3) hext1_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 hext3 hext2_pk hext3_pk)), ?_, hroomM, ?_, ?_, ?_, ?_, hw1', ?_, hglv, hmt.1,
                henv3'.trans (henv2'.trans henv1')⟩ <;>
                try dsimp only
              · rw [hmode]; exact hmod3
              · rw [hrt1n]; lia
              · exact racc_mono hracc (by rw [hrt1n]; lia) (by rw [hrt1n]; lia)
              · rw [hrt1n]; exact Nat.le_refl _
              · lia
              · lia
              · exact fun c hc => IsNameN.ext hext3 (hmt.2 c hc)
            · exact ⟨by rw [← hsaved.2.2.2.2.1]; exact h14, by rw [← hsaved.2.2.2.2.2]; exact h15, hregt, hrep,
                htop, hslack, hroom, hacc, hracc, hnsacc, by rw [hrt]; exact harea, by rw [hrt]; exact hal0,
                ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hst, hW, by rw [hrt]; exact hneed, by rw [hrt]; exact hlt⟩
            · rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by lia)
            · rw [hrax4, Nat.sub_self, Nat.mul_zero]; exact (BitVec.add_zero rtc).symm
            · rw [Nat.sub_self, Nat.mul_zero, Nat.add_zero]
          · simp only [CellMem, Slots, nkSig, Nat.sub_self, Nat.mul_zero, List.take_zero, actOf, List.map_nil,
              KSeg, pointsToWords64_cons, pointsToWords64_nil, BitVec.add_zero, true_sepConj,
              hrt, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1, ← hdi, ← hdx, ← hr8, hsiv, hcxv,
              hr9v, hsumv]
            rw [area_join112 h8']
            xnormt
            have hm2 := SepProp.Satisfies.mono (sepConj_mono_left (entry_span x.rt rta s2.regs.rax.toBitVec rtb
              s3.regs.rax.toBitVec rtc mates grp.length ws hrt1' hL1 hL2 hG1 hG2 hwsl))
              (SepProp.Satisfies.mono (by xent) hm)
            clear hm
            have hz : (rtc + BitVec.ofNat 64 (32 * grp.length)).toNat - (rtc.toNat + 32 * grp.length) = 0 := by
              rw [hrt1n, Nat.sub_self]
            simp only [Nat.add_zero, hz, roomBytes_zero, emp_sepConj, sepConj_emp]
            exact sat_keep (by xent) hm2
          · lia

theorem r_entry {k : Nat} (hk : XInfixAt newCode k) (nd ndW ndM ndG : Nat) (mode : ConLeche.CheckMode)
    (hws : (ConLecheX86.F2.Prove.F11.NestSt.walkStackKC T).Meets 0 (Kraken.Labels.label! "ib_nest_walk_stack"))
    (hfm : (frameMatesKC T ndM).Meets 0 (Kraken.Labels.label! "ib_nest_frame_mates"))
    (hgg : (growGroupKC T mode ndG).Meets 0 (Kraken.Labels.label! "ib_nest_grow_group"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (x : IArgs T NKA) (R : SepProp) (ra : Int64) (t : MachineData)
    (hndM : ndM + 112 ≤ cStackSlack) (hndG : ndG + 112 ≤ cStackSlack) (hmode : x.a.mode = mode)
    (hregt : (nkSig nd).regs x.σ x.a t)
    : (cuts2 T nd x R ra t).Region ((ncnC T nd).Outcome 0 x R ra t) .entry :=
  r_entry_of T hk nd ndW ndM ndG mode hws hfm hgg hal x R ra t hndM hndG hmode hregt
