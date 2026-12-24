import ConLecheX86.F2.Prove.F11.Iota.RuleReadsTop
import ConLecheX86.F2.Prove.F11.Iota.RuleReadsEnv
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.F11.Iota.PartsJoin
import ConLecheX86.F2.Prove.F11.Iota.RuleReadsFacts
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.RuleReadsForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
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
import ConLecheX86.F2.Prove.F7.FindStable
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7 ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F11.Iota.RuleReads
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

/-! ## The model's runs after `ib_iota_parts_of` -/

section Runs

variable [XHost] (T : TierI) {fe : EnvV} {cv : CValH} {mI rP i : Nat} {rl : RecRuleH}
variable {r : IotaRec} {p' : IIotaParts} {σ σ1 σ2 : RState}

/-- **`PALive` at a later store**, from its three parts' own extension lemmas (`LiveE.ext`,
`isSome_decodeN_of_ext`, `FireLive.ext`): what `ib_rule_reads` is given at its entry still holds at the store
`env_find` returns in. -/
theorem palive_ext {st st' : Store} {cij : CInfoH} {rl : RecRuleH} (hx : st.Ext st')
    (h : PALive st cij rl) : PALive st' cij rl :=
  ⟨LiveE.ext hx h.1, fun n hn => isSome_decodeN_of_ext hx (h.2.1 n hn), FireLive.ext hx h.2.2⟩

theorem room_seg_len_le {rb rt rt' rl : BitVec 64} {ws : List (BitVec 64)}
    (hsize : rl.toNat - rb.toNat ≤ 2 ^ 30) (h0 : IbRoomOK rb rt rl) (h1 : IbRoomOK rb rt' rl)
    (hrt : rt'.toNat = rt.toNat + 8 * ws.length) : ws.length ≤ 2 ^ 27 := by
  have := h0.le1
  have := h1.le2
  lia

/-- `room_seg_len_le` in the form `sigPR.regs` asks for (`2 ^ 27 ≤ 2 ^ 32`). -/
theorem room_seg_len_lt {rb rt rt' rl : BitVec 64} {ws : List (BitVec 64)}
    (hsize : rl.toNat - rb.toNat ≤ 2 ^ 30) (h0 : IbRoomOK rb rt rl) (h1 : IbRoomOK rb rt' rl)
    (hrt : rt'.toNat = rt.toNat + 8 * ws.length) : ws.length ≤ 2 ^ 32 :=
  Nat.le_trans (room_seg_len_le hsize h0 h1 hrt) (Nat.pow_le_pow_right (by lia) (by lia))

/-- **The record `ib_iota_parts_of` builds keeps the IotaRec's US and its PAR list**: the
model's only `some` result is `⟨fds, idx, rr.us, rr.params⟩`. The reader of that record (`ib_iota_parts_rel`) therefore reads the PAR list where
`IotaRecIn` already put it, in the CALLER's segment, and `PartsOfIn`'s PAR clause is the right one for the text. -/
theorem partsOf_us_params {nIdx : Nat}
    (h : (@iotaPartsOfAtF2 RState T.I r rP nIdx i rl) σ = .ok (some p', σ1)) :
    p'.us = r.us ∧ p'.params = r.params := by
  unfold iotaPartsOfAtF2 at h
  by_cases hi : i < r.minors.length
  case neg =>
    rw [if_neg hi, show ((pure none : RM (Option IIotaParts)) σ) = Except.ok (none, σ) from rfl] at h
    simp at h
  case pos =>
    rw [if_pos hi] at h
    cases h1 : (@exprGetDF2 RState T.I r.pre (r.minors.getD i 0)) σ with
    | error e => rw [RM.bind_err h1] at h; simp at h
    | ok v1 =>
      obtain ⟨d, σa⟩ := v1
      rw [RM.bind_ok h1] at h
      cases h2 : (@stripPis RState T.I rl.nfields d) σa with
      | error e => rw [RM.bind_err h2] at h; simp at h
      | ok v2 =>
        obtain ⟨o2, σb⟩ := v2
        rw [RM.bind_ok h2] at h
        cases o2 with
        | none =>
          dsimp only at h
          rw [show ((pure none : RM (Option IIotaParts)) σb) = Except.ok (none, σb) from rfl] at h
          simp at h
        | some fi =>
          obtain ⟨fd, inner⟩ := fi
          dsimp only at h
          cases h3 : (@liftFieldDomsF2 RState T.I (rP - r.minors.getD i 0) fd 0) σb with
          | error e => rw [RM.bind_err h3] at h; simp at h
          | ok v3 =>
            obtain ⟨fds, σc⟩ := v3
            rw [RM.bind_ok h3] at h
            cases h4 : (@piTele RState T.I coreWalkFuel inner) σc with
            | error e => rw [RM.bind_err h4] at h; simp at h
            | ok v4 =>
              obtain ⟨tt, σd⟩ := v4
              rw [RM.bind_ok h4] at h
              cases h5 : (@getAppArgs RState T.I coreWalkFuel tt.2) σd with
              | error e => rw [RM.bind_err h5] at h; simp at h
              | ok v5 =>
                obtain ⟨args, σe⟩ := v5
                rw [RM.bind_ok h5] at h
                cases h6 : (@liftIdxArgsF2 RState T.I (rP - r.minors.getD i 0) tt.1 rl.nfields
                    (args.take nIdx)) σe with
                | error e => rw [RM.bind_err h6] at h; simp at h
                | ok v6 =>
                  obtain ⟨idx, σf⟩ := v6
                  rw [RM.bind_ok h6, show ((pure (some (⟨fds, idx, r.us, r.params⟩ : IIotaParts)) :
                    RM (Option IIotaParts)) σf) = Except.ok (some ⟨fds, idx, r.us, r.params⟩, σf) from rfl] at h
                  simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
                  rw [← h.1]
                  exact ⟨rfl, rfl⟩

/-- The constructor's name is not in the environment: the answer is `false`. -/
theorem rr_find_none (h1 : (@iotaPartsOfAtF2 RState T.I r rP (mI - rP) i rl) σ = .ok (some p', σ1))
    (h2 : fe.findV σ1.store rl.ctor = none) :
    (@ruleReadsF2 RState T.I fe cv (some r) mI rP i rl) σ = .ok (false, σ1) := by
  rw [rr_find T h1, h2]; rfl

/-- It is in the environment but is not a constructor: the answer is `false`. -/
theorem rr_find_other {ci : CInfoH} (h1 : (@iotaPartsOfAtF2 RState T.I r rP (mI - rP) i rl) σ = .ok (some p', σ1))
    (h2 : fe.findV σ1.store rl.ctor = some ci)
    (h3 : ∀ cvj cnP nf ind, ci ≠ .ctorInfo cvj cnP nf ind) :
    (@ruleReadsF2 RState T.I fe cv (some r) mI rP i rl) σ = .ok (false, σ1) := by
  rw [rr_find T h1, h2]
  cases ci with
  | ctorInfo cvj cnP nf ind => exact absurd rfl (h3 cvj cnP nf ind)
  | _ => rfl

/-- The parts read through the constructor are not there: the answer is `false`. -/
theorem rr_at_none {cvj : CValH} {cnP nf ind : Nat}
    (h1 : (@iotaPartsOfAtF2 RState T.I r rP (mI - rP) i rl) σ = .ok (some p', σ1))
    (h2 : fe.findV σ1.store rl.ctor = some (.ctorInfo cvj cnP nf ind))
    (h3 : (@iotaPartsAtF2 RState T.I cvj cnP mI rP rl) σ1 = .ok (none, σ2)) :
    (@ruleReadsF2 RState T.I fe cv (some r) mI rP i rl) σ = .ok (false, σ2) := by
  rw [rr_find T h1, h2]
  show (do
    match ← (@iotaPartsAtF2 RState T.I cvj cnP mI rP rl) with
    | some (p, pd) => (@iotaPartsRelF2 RState T.I fe cnP cv rl p' p pd)
    | none => pure false : RM Bool) σ1 = _
  rw [RM.bind_ok h3]; rfl

/-- Both sets of parts are there: the answer is `iotaPartsRel`'s. -/
theorem rr_rel {cvj : CValH} {cnP nf ind : Nat} {p : IIotaParts} {pd : List Handle}
    (h1 : (@iotaPartsOfAtF2 RState T.I r rP (mI - rP) i rl) σ = .ok (some p', σ1))
    (h2 : fe.findV σ1.store rl.ctor = some (.ctorInfo cvj cnP nf ind))
    (h3 : (@iotaPartsAtF2 RState T.I cvj cnP mI rP rl) σ1 = .ok (some (p, pd), σ2)) :
    (@ruleReadsF2 RState T.I fe cv (some r) mI rP i rl) σ =
      (@iotaPartsRelF2 RState T.I fe cnP cv rl p' p pd) σ2 := by
  rw [rr_find T h1, h2]
  show (do
    match ← (@iotaPartsAtF2 RState T.I cvj cnP mI rP rl) with
    | some (p, pd) => (@iotaPartsRelF2 RState T.I fe cnP cv rl p' p pd)
    | none => pure false : RM Bool) σ1 = _
  rw [RM.bind_ok h3]

end Runs

/-! ## The room given back as one span -/

variable [XHost]

/-- Two adjacent spans of bytes are one. -/
theorem junk_join {a b c : BitVec 64} (h1 : a.toNat ≤ b.toNat) (h2 : b.toNat ≤ c.toNat) :
    (memRegion a (b.toNat - a.toNat) ∗ memRegion b (c.toNat - b.toNat)) = memRegion a (c.toNat - a.toNat) := by
  have := c.isLt
  have e : c.toNat - a.toNat = (b.toNat - a.toNat) + (c.toNat - b.toNat) := by lia
  rw [e, memRegion_split _ _ _ (by lia)]
  congr 2
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := b.isLt; lia

/-- Words are bytes. -/
theorem words_region : ∀ (a : BitVec 64) (ws : List (BitVec 64)), 8 * ws.length ≤ 2 ^ 64 →
    (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length)
  | a, [], _ => by rw [pointsToWords64_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact Entails.refl _
  | a, w :: ws, h => by
    rw [pointsToWords64_cons, List.length_cons, show 8 * (ws.length + 1) = 8 + 8 * ws.length by lia,
      memRegion_split a 8 _ (by simp only [List.length_cons] at h; lia)]
    exact sepConj_mono (pointsTo64_memRegion _ _) (words_region _ ws (by simp only [List.length_cons] at h; lia))

/-- The room's free bytes split into one span the function gave back. -/
theorem room1 {rt rt1 rl : BitVec 64} (h1 : rt.toNat ≤ rt1.toNat) (h2 : rt1.toNat ≤ rl.toNat) :
    memRegion rt (rl.toNat - rt.toNat) =
      memRegion rt (rt1.toNat - rt.toNat) ∗ memRegion rt1 (rl.toNat - rt1.toNat) :=
  (junk_join h1 h2).symm

/-- ... into two. -/
theorem room2 {rt rt1 rt2 rl : BitVec 64} (h1 : rt.toNat ≤ rt1.toNat) (h2 : rt1.toNat ≤ rt2.toNat)
    (h3 : rt2.toNat ≤ rl.toNat) :
    memRegion rt (rl.toNat - rt.toNat) =
      memRegion rt (rt1.toNat - rt.toNat) ∗ memRegion rt1 (rt2.toNat - rt1.toNat) ∗
        memRegion rt2 (rl.toNat - rt2.toNat) := by
  rw [room1 h1 (Nat.le_trans h2 h3), room1 h2 h3]

/-! ## The rule's two u32 fields -/

/-- A word as its two halves. -/
theorem word_halves (a w : BitVec 64) :
    (a ↦₆₄* [w]) = ((a ↦₃₂ w.extractLsb' 0 32) ∗ ((a + 4#64) ↦₃₂ w.extractLsb' 32 32)) := by
  simp only [pointsToWords64, pointsTo64_halves, sepConj_emp]

theorem any_of {P Q F : SepProp} {m : DataMem} (h : P ⊢ F ∗ Q) (hm : m ⊨ P) : m ⊨ anyHeap ∗ F := by
  have h1 := SepProp.Satisfies.mono h hm
  rw [SepProp.sepConj_comm] at h1
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) h1

/-! ## The region of `ib_rule_reads__nidx`: the four calls, the exits, the tail -/

/-! ## Facts read off the memory assertion -/

/-- A pure factor of the memory assertion is a fact. -/
theorem sat_pure {Q F : SepProp} {m : Mem 64} {p : Prop} (hq : Q ⊢ ⌜p⌝ ∗ F) (hm : m ⊨ Q) : p := by
  obtain ⟨hp, hh, -⟩ := hm
  obtain ⟨-, -, -, -, ⟨-, hpp⟩, -⟩ := hq hp hh
  exact hpp

/-- The words a callee left in the room are plain bytes again. -/
theorem sat_words_region {Q F : SepProp} {m : Mem 64} {ad : BitVec 64} {ws : List (BitVec 64)} {n : Nat}
    (hq : Q ⊢ (ad ↦₆₄* ws) ∗ F) (hn : n = 8 * ws.length) (hb : 8 * ws.length ≤ 2 ^ 64) (hm : m ⊨ Q) :
    m ⊨ memRegion ad n ∗ F := by
  subst hn
  exact SepProp.Satisfies.mono
    (SepProp.entails_trans hq (SepProp.sepConj_mono_left (words_region _ _ hb))) hm

/-- The area of the CREC that `env_find` answered with. -/
theorem crecAt_area {e : EnvImg} {c : CInfoH} {rax rdx : BitVec 64} (h : CRecAt e c rax rdx) :
    ∃ ws lim o, Area e rdx ws lim ∧ rax = rdx + BitVec.ofNat 64 (8 * o) ∧ CRecOK ws lim o c := by
  obtain ⟨o, h | h⟩ := h
  · exact ⟨e.ews, e.et, o, Or.inl ⟨h.2.1, rfl, rfl⟩, by rw [h.1, h.2.1], h.2.2⟩
  · exact ⟨e.rws, e.rt, o, Or.inr ⟨h.2.1, rfl, rfl⟩, by rw [h.1, h.2.1], h.2.2⟩

/-- A written stack slot is plain bytes again. -/
theorem sat_cell_region {Q F : SepProp} {m : Mem 64} {a v : BitVec 64}
    (hq : Q ⊢ (a ↦₆₄ v) ∗ F) (hm : m ⊨ Q) : m ⊨ memRegion a 8 ∗ F :=
  SepProp.Satisfies.mono (SepProp.entails_trans hq (SepProp.sepConj_mono_left (pointsTo64_memRegion _ _))) hm

theorem rd_low' {Q F : SepProp} {a : BitVec 64} {ws : List (BitVec 64)} (hq : Q ⊢ (a ↦₆₄* ws) ∗ F) (j : Nat)
    (hj : j < ws.length) (w : Width) {addr : BitVec 64} (haddr : addr = a + BitVec.ofNat 64 (8 * j)) :
    X86WP.MemRd (SepProp.Satisfies Q) addr w ((ws.getD j 0#64).setWidth w.bits) := by
  subst haddr
  rw [ConLecheX86.Prove.Store.words_cell a ws j hj, SepProp.sepConj_assoc] at hq
  exact MemRd.of_pts64_low hq

theorem wpS_rdl' {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {a : BitVec 64} {ws : List (BitVec 64)} (hq : P ⊢ (a ↦₆₄* ws) ∗ F) (j : Nat)
    (hj : j < ws.length) (w : Width) {addr : BitVec 64} (haddr : addr = a + BitVec.ofNat 64 (8 * j))
    (k : X86WP.MemRd (SepProp.Satisfies P) addr w ((ws.getD j 0#64).setWidth w.bits) →
      X86WP.wpS p Q E s (SepProp.Satisfies P)) :
    X86WP.wpS p Q E s (SepProp.Satisfies P) := k (rd_low' hq j hj w haddr)

theorem wpS_openRoom {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {F : SepProp} {φ ψ : List (BitVec 64) → Prop} {C : List (BitVec 64) → SepProp}
    (h : ∀ ws, φ ws → ψ ws → wpS p Q E s (SepProp.Satisfies (C ws ∗ F))) :
    wpS p Q E s (SepProp.Satisfies ((∃∗ ws : List (BitVec 64), ⌜φ ws⌝ ∗ (⌜ψ ws⌝ ∗ C ws)) ∗ F)) := by
  intro m hm
  obtain ⟨hp, hh, hk⟩ := hm
  rw [sepExists_sepConj_left] at hh
  obtain ⟨ws, hh⟩ := hh
  dsimp only at hh
  rw [sepConj_assoc (⌜φ ws⌝) (⌜ψ ws⌝ ∗ C ws) F, pure_sepConj] at hh
  obtain ⟨hφ, hh⟩ := hh
  rw [sepConj_assoc (⌜ψ ws⌝) (C ws) F, pure_sepConj] at hh
  obtain ⟨hψ, hh⟩ := hh
  exact h ws hφ hψ m ⟨hp, hh, hk⟩

/-- The kind byte of a CREC word. -/
theorem zx8 (w : BitVec 64) : (BitVec.setWidth 8 w).toNat = fld w 0 8 := by
  simp only [BitVec.toNat_setWidth, fld, Nat.pow_zero, Nat.div_one]

/-- A u32 field of a word, loaded into a 64-bit register. -/
theorem zx32 (w : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = fld w 0 32 := by
  simp only [BitVec.toNat_setWidth, fld, Nat.pow_zero, Nat.div_one]
  lia

/-- The kind byte 5 is a constructor (`KindAt` pins a different byte for every other kind). -/
theorem kind5_ctor {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (h : KindAt ws lim o c)
    (h5 : fld (ws.getD o 0) 0 8 = 5) : ∃ cv np nf ind, c = .ctorInfo cv np nf ind := by
  cases c with
  | axiomInfo cv => simp only [KindAt] at h; lia
  | defnInfo cv v hh => simp only [KindAt] at h; lia
  | thmInfo cv => simp only [KindAt] at h; lia
  | indInfo cv capsF2 => simp only [KindAt] at h; lia
  | ctorInfo cv np nf ind => exact ⟨cv, np, nf, ind, rfl⟩
  | recInfo cv mI rP isK rulesF2 => simp only [KindAt] at h; lia

/-- What two F11 calls keep of the image, in one step. -/
theorem igeom_trans {T : TierI} {x y z : KImg T.V} (h1 : IGeom T x y) (h2 : IGeom T y z) : IGeom T x z :=
  ⟨h1.1.trans h2.1, T.V.tGeom_trans h1.2.1 h2.2.1, h2.2.2.1.trans h1.2.2.1,
    T.V.keptGeom_trans h1.2.2.2.1 h2.2.2.2.1, T.V.envG_trans h1.2.2.2.2 h2.2.2.2.2⟩

section Chain

variable (T : TierI) (L : F2.Prove.F11.Leaf.EnvLink T.V)

set_option maxHeartbeats 4000000 in
theorem r_nidx {k : Nat} (hk : XInfixAt RuleReads.code k) (nd ndc : Nat) (hnd : 160 + ndc ≤ nd)
    (hpo : (iotaPartsOfK T ndc).Meets 0 (Kraken.Labels.label! "ib_iota_parts_of"))
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hpa : (iotaPartsAtK T L ndc).Meets 0 (Kraken.Labels.label! "ib_iota_parts_at"))
    (hpr : (iotaPartsRelK T L ndc).Meets 0 (Kraken.Labels.label! "ib_iota_parts_rel"))
    (x : IArgs T RR) (R : SepProp) (ra : Int64) (t : MachineData) (rla : BitVec 64) (r0 : IotaRec)
    (hw0 : 0 < x.rt.toNat)
    (hpal : ∀ cij c b, x.fe.findV x.σ.store x.a.rl.ctor = some cij →
      CRecAt (L.img x.x.env) cij c b → PALive x.σ.store cij x.a.rl)
    (hwf : ∀ q : IotaRec, x.a.rr = some q →
      (∀ j ∈ q.minors, j < q.pre.length ∧ j ≤ IR.rP x.a.ci) ∧ (∀ d ∈ q.pre, LiveE x.σ.store d))
    (hbal : x.a.base.toNat % 8 = 0) (hbnw : x.a.base.toNat + 8 * x.a.ws.length ≤ 2 ^ 64)
    (hrbsz : RbSize T x) (hwslen : x.a.ws.length ≤ 2 ^ 32)
    (hctyp : LiveE x.σ.store x.a.ci.cv.type) :
    (cuts T L nd x R ra t).Region ((ruleReadsK T L nd).Outcome 0 x R ra t) (.nidx rla r0) := by
  xenter hk
  obtain ⟨hsp, hdf, hkept, h14s, h15s, hbx, hbp, h12, h13, hdi, hsi, hdx, hcx, hal, hN, hacc, hrr, hslot⟩ := hpre
  obtain ⟨h14, h15, hnm, hRne, hIn, hus, hrep, hφ, hlim, hneed, hroom⟩ := id hN
  obtain ⟨hka, hra, hxa, harea⟩ := id hacc
  have h14x : s.regs.r14.toBitVec = x.S := by rw [h14s]; exact h14
  have h15x : s.regs.r15.toBitVec = x.B := by rw [h15s]; exact h15
  have hrsp : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 72 := by
    have := t.regs.rsp.toBitVec.isLt
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  obtain ⟨cws, clim, o, hA, hr, hok, ⟨cv, mI, rP, kk, rulesF2, hci⟩, hrl, hrla⟩ := id hslot
  have hER := L.rep hrep.2.2.1
  obtain ⟨hlimw, hgeo⟩ := area_facts hER hA
  have hwc := area_acc (L.acc _ _ _ hka.2.2.1) hA
  obtain ⟨-, -, -, -, -, hrules⟩ : _ := by have := hok.2.2.2.2; rw [hci] at this; exact this
  have hrl' : rulesF2[x.a.i]? = some x.a.rl := by rw [← hrl, hci]; rfl
  obtain ⟨hilt, hrli⟩ := List.getElem?_eq_some_iff.mp hrl'
  have hRA : RuleAt cws clim (fld (cws.getD (o + 4) 0) 32 32 + 2 * x.a.i) x.a.rl := by
    have := hrules x.a.i hilt; rwa [hrli] at this
  obtain ⟨ro, hro⟩ : ∃ ro : Nat, ro = fld (cws.getD (o + 4) 0) 32 32 + 2 * x.a.i := ⟨_, rfl⟩
  rw [← hro] at hRA hrla
  obtain ⟨hro2, hctor, hnf, -, -⟩ := id hRA
  have hnf32 : x.a.rl.nfields < 2 ^ 32 := RuleReadsFacts.nfields_lt_of_ruleSlot hslot
  obtain ⟨G, hG⟩ := kcells_words T L (S := x.S) (B := x.B) (x := x.x) hA ro 1 (by lia)
  rw [take_drop_one _ _ (by lia), word_halves] at hG
  have hadr : x.a.rb + BitVec.ofNat 64 (8 * ro) = s.regs.r13.toBitVec := by rw [h13, hrla]
  rw [hadr] at hG
  have hrd8 : RdOK s.regs.r13.toBitVec 8 := by
    rw [← hadr]
    refine RdOK.within_wr hwc ?_
    rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]
    lia
  have hrdB : RdOK (s.regs.r13.toBitVec + 4#64) 4 :=
    RdOK.within hrd8 (by rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; lia)
  have hrdA : RdOK s.regs.r13.toBitVec 4 :=
    RdOK.within hrd8 (by rw [BitVec.sub_self, BitVec.toNat_zero]; lia)
  have e0 : t.regs.rsp.toBitVec - 72#64 = s.regs.rsp.toBitVec := by rw [hsp]
  have e8 : t.regs.rsp.toBitVec - 64#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e16 : t.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e24 : t.regs.rsp.toBitVec - 48#64 = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e32 : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec + 32#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e40 : t.regs.rsp.toBitVec - 32#64 = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e48 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec + 48#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e56 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 56#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e64 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 64#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e72 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 72#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [FrameMem, IbRoom]
  rw [hG, ← h14x, e0, e8, e16, e24, e32, e40, e48, e56, e64, e72]
  have hra' := hra
  rw [← h14x] at hra'
  obtain ⟨hr936, hw944, hr952, hwroom⟩ := hra'
  have hrsp8 : t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 := by
    rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have harea8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 80) (by lia)
    rwa [hrsp8] at this
  xrun hk
  xcallKW hpo with (⟨x.S, x.B, x.fe, x.x, x.σ, x.φ, x.lo, x.lim, x.rb, x.rt, x.rl,
      ⟨x.a.base, x.a.ws, x.a.R, r0, IR.rP x.a.ci, IR.mI x.a.ci - IR.rP x.a.ci, x.a.i, x.a.rl⟩⟩ : IArgs T PO)
    (frame := F1)
  case hmem => simp only [IAt, IbRoom, sigPO]; rw [hG, ← h14x]; xent
  case h14 => exact h14x
  case h15 => exact h15x
  case hregs =>
    simp only [sigPO, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hdi, hsi, hdx, hcx, ?_, hnf32, hIn, (hwf r0 hrr).1, (hwf r0 hrr).2, hbal, hbnw⟩
    show (BitVec.setWidth 64 (BitVec.extractLsb' 32 32 (cws.getD ro 0#64))).toNat = _
    rw [zx_ex]; exact hnf
  case hrep => exact hrep
  case htop => exact hφ
  case hlo => exact hlim
  case hneed => simp only [sigPO]; lia
  case hroom => exact hroom
  case hw => exact hw0
  case hacc => exact hka
  case hracc => exact hra
  case hxacc => exact hxa
  case harea => exact harea8
  case hal => exact hal0
  case hdf => exact hdf
  case hend =>
    intro ra' a' s1 hg hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKW.out_end_of T hg (by simp only [callEntry]; exact h14s)
      (by simp only [callEntry]; exact h15s) hkept (any_of (by xent) hm')))
  case hret =>
    intro s1 v1 σ1 x1 φ1 rt1 hmod1 hres1 hrep1 hgeo1 hacc1 hext1 hφ1 hext1_pk hrt1 hroom1 henv1
    dsimp only at hmod1
    simp only [sigPO, afterCall, MachineData.noMem] at hres1
    have hφ1x : φ1 ≤ x.φ := hφ1
    have hrt1x : x.rt.toNat ≤ rt1.toNat := hrt1
    have hφ64 : φ1 < 2 ^ 64 := by
      have hft : ConLecheX86.Prove.F7.fuelTop = 4611686018427387904 := rfl
      lia
    have h72' : x.lo.toNat + 72 ≤ t.regs.rsp.toBitVec.toNat := by lia
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 72) h72'
    have hA1 : Area (L.img x1.env) x.a.rb cws clim := by rw [henv1]; exact hA
    obtain ⟨G1, hG1⟩ := kcells_words T L (S := x.S) (B := x.B) (x := x1) hA1 ro 1 (by lia)
    rw [take_drop_one _ _ (by lia), word_halves, hadr] at hG1
    simp only [IAt, IbRoom, sigPO]
    rw [hG1, ← h14x]
    xstep 5
    rotate_right 1
    all_goals try
      (show X86WP.ExitS _ _ _ _
       have Ex := fun (_ : Unit) => (⟨⟨hnd, hw0, hbal, hsp, hdf, h14s, h15s, hbx, hbp⟩, ⟨h12, h13, hdi, hsi, hdx, hcx,
           hal, hrr, h14⟩, ⟨h15, hRne, hus, hφ, hlim, hneed, h14x, h15x, hrsp⟩, ⟨hal0, hr, hci, hrl, hrl', hrli, hrla,
           hro, hro2⟩, ⟨hctor, hnf, hnf32, hG, hadr, e0, e8, e16, e24⟩, ⟨e32, e40, e48, e56, e64, e72, hrsp8, hmod1,
           hφ1⟩, ⟨hrt1, henv1, hφ1x, hrt1x, hφ64, h72', hG1⟩⟩ :
           (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
           ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
           _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
       clear hnd hw0 hbal hsp hdf h14s h15s hbx hbp h12 h13 hdi hsi hdx hcx hal hrr h14 h15 hRne hus hφ hlim hneed
         h14x h15x hrsp hal0 hr hci hrl hrl' hrli hrla hro hro2 hctor hnf hnf32 hG hadr e0 e8 e16 e24 e32 e40 e48 e56
         e64 e72 hrsp8 hmod1 hφ1 hrt1 henv1 hφ1x hrt1x hφ64 h72' hG1
       xrun hk
       obtain ⟨⟨hnd, hw0, hbal, hsp, hdf, h14s, h15s, hbx, hbp⟩, ⟨h12, h13, hdi, hsi, hdx, hcx, hal, hrr, h14⟩, ⟨h15,
           hRne, hus, hφ, hlim, hneed, h14x, h15x, hrsp⟩, ⟨hal0, hr, hci, hrl, hrl', hrli, hrla, hro, hro2⟩, ⟨hctor,
           hnf, hnf32, hG, hadr, e0, e8, e16, e24⟩, ⟨e32, e40, e48, e56, e64, e72, hrsp8, hmod1, hφ1⟩, ⟨hrt1, henv1,
           hφ1x, hrt1x, hφ64, h72', hG1⟩⟩ := Ex ())
    ·
      have hbf : (s1.regs.rax.toBitVec == 0#64) = false := by assumption
      have hne1 : ¬ (s1.regs.rax.toBitVec = 0#64) := by simpa using hbf
      obtain ⟨p', hsome⟩ : ∃ p', v1 = some p' := by
        cases v1 with
        | none => exact absurd (hres1.1.mpr rfl) hne1
        | some p' => exact ⟨p', rfl⟩
      subst hsome
      rw [← hG1]
      try dsimp only
      simp only [RoomWords]
      refine wpS_conseq (M' := SepProp.Satisfies ((∃∗ ws1 : List (BitVec 64),
          ⌜PartsOfIn x.a.base x.a.ws x.a.R x.rt ws1 s1.regs.rax.toBitVec.toNat p'⌝ ∗
            (⌜rt1.toNat = x.rt.toNat + 8 * ws1.length⌝ ∗ (x.rt ↦₆₄* ws1))) ∗ ?Rest1))
        (fun m hm => SepProp.Satisfies.mono (by xent) hm) ?_
      refine wpS_openRoom (fun ws1 hP1 hL1 => ?_)
      have hnm1 : ∃ v, σ1.store.node? x.a.rl.ctor = some (Node.n v) := by
        obtain ⟨v, hv⟩ := hnm; exact ⟨v, hext1.node? hv⟩
      refine wpS_callEnvFindL T L (F := ?F2) (by xtgt) hef x.S x.B x.lo x.lim x.fe x1 σ1 φ1 x.a.rl.ctor
        ?hmem h14x h15x ?hrdi hnm1 hrep1 hφ64 hacc1 harea8
        (show x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat by lia) hal0
        (by first | rfl | exact hdf | assumption) ?hret ?hend
      case hmem =>
        rw [h14x]
        xent
      case hrdi =>
        show (BitVec.setWidth 64 (BitVec.extractLsb' 0 32 (cws.getD ro 0#64))).toNat = _
        rw [zx_ex]; exact hctor
      case hend =>
        intro ra' a' s2 hg hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKW.out_end_of T hg (by simp only [callEntry]; exact h14s)
          (by simp only [callEntry]; exact h15s) hkept (any_of (by xent) hm')))
      case hret =>
        intro s2 φ2 hφ2 hans hdi2
        simp only [FindAnsL] at hans
        rw [← h14x]
        xstep 2
        rotate_right 1
        all_goals try
          (show X86WP.ExitS _ _ _ _
           have Ex := fun (_ : Unit) => (⟨⟨hnd, hw0, hbal, hsp, hdf, h14s, h15s, hbx, hbp⟩, ⟨h12, h13, hdi, hsi, hdx,
               hcx, hal, hrr, h14⟩, ⟨h15, hRne, hus, hφ, hlim, hneed, h14x, h15x, hrsp⟩, ⟨hal0, hr, hci, hrl, hrl',
               hrli, hrla, hro, hro2⟩, ⟨hctor, hnf, hnf32, hG, hadr, e0, e8, e16, e24⟩, ⟨e32, e40, e48, e56, e64, e72,
               hrsp8, hφ1, hrt1⟩, ⟨henv1, hφ1x, hrt1x, hφ64, h72', hG1, hbf, hne1, hmod1⟩, ⟨hφ2, hdi2⟩⟩ :
               (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
               ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧
               _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _))
           clear hnd hw0 hbal hsp hdf h14s h15s hbx hbp h12 h13 hdi hsi hdx hcx hal hrr h14 h15 hRne hus hφ hlim hneed
             h14x h15x hrsp hal0 hr hci hrl hrl' hrli hrla hro hro2 hctor hnf hnf32 hG hadr e0 e8 e16 e24 e32 e40 e48
             e56 e64 e72 hrsp8 hφ1 hrt1 henv1 hφ1x hrt1x hφ64 h72' hG1 hbf hne1 hmod1 hφ2 hdi2
           xrun hk
           obtain ⟨⟨hnd, hw0, hbal, hsp, hdf, h14s, h15s, hbx, hbp⟩, ⟨h12, h13, hdi, hsi, hdx, hcx, hal, hrr, h14⟩,
               ⟨h15, hRne, hus, hφ, hlim, hneed, h14x, h15x, hrsp⟩, ⟨hal0, hr, hci, hrl, hrl', hrli, hrla, hro, hro2⟩,
               ⟨hctor, hnf, hnf32, hG, hadr, e0, e8, e16, e24⟩, ⟨e32, e40, e48, e56, e64, e72, hrsp8, hφ1, hrt1⟩,
               ⟨henv1, hφ1x, hrt1x, hφ64, h72', hG1, hbf, hne1, hmod1⟩, ⟨hφ2, hdi2⟩⟩ := Ex ())
        ·
          have hbf2 : (s2.regs.rax.toBitVec == 0#64) = false := by assumption
          have hne2 : ¬ (s2.regs.rax.toBitVec = 0#64) := by simpa using hbf2
          obtain ⟨cj, hfind⟩ : ∃ c, x.fe.findV σ1.store x.a.rl.ctor = some c := by
            cases hf : x.fe.findV σ1.store x.a.rl.ctor with
            | none => rw [hf] at hans; exact absurd hans.1 hne2
            | some c => exact ⟨c, rfl⟩
          rw [hfind] at hans
          have hcr2 : CRecAt (L.img x1.env) cj s2.regs.rax.toBitVec s2.regs.rdx.toBitVec := hans
          obtain ⟨cws2, clim2, o2, hA2, hrax2, hCOK2⟩ := crecAt_area hcr2
          obtain ⟨hlim2, -⟩ := area_facts (L.rep hrep1.2.2.1) hA2
          have ho2 : o2 + 1 ≤ cws2.length := by have := hCOK2.1; lia
          have hwc2 := area_acc (L.acc _ _ _ hacc1.2.2.1) hA2
          have hrdc : RdOK s2.regs.rax.toBitVec 8 := by
            rw [hrax2]
            refine RdOK.within_wr hwc2 ?_
            rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]
            have := hCOK2.1
            lia
          have hrdc1 : RdOK s2.regs.rax.toBitVec 1 :=
            RdOK.within hrdc (by rw [BitVec.sub_self, BitVec.toNat_zero]; lia)
          obtain ⟨G2, hG2⟩ := kcells_words T L (S := s.regs.r14.toBitVec) (B := x.B) (x := x1) hA2 o2 1 ho2
          rw [take_drop_one _ _ ho2] at hG2
          rw [hG2]
          refine wpS_rdl' (a := s2.regs.rdx.toBitVec + BitVec.ofNat 64 (8 * o2))
            (ws := [cws2.getD o2 0#64]) (by xent) 0 (by simp) .W8
            (addr := s2.regs.rax.toBitVec) (by rw [hrax2]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (fun hrd => ?_)
          xstep 9
          rotate_right 1
          all_goals try
            (show X86WP.ExitS _ _ _ _
             have Ex := fun (_ : Unit) => (⟨⟨hnd, hw0, hbal, hsp, hdf, h14s, h15s, hbx, hbp⟩, ⟨h12, h13, hdi, hsi,
                 hdx, hcx, hal, hrr, h14⟩, ⟨h15, hRne, hus, hφ, hlim, hneed, h14x, h15x, hrsp⟩, ⟨hal0, hr, hci, hrl,
                 hrl', hrli, hrla, hro, hro2⟩, ⟨hctor, hnf, hnf32, hG, hadr, e0, e8, e16, e24⟩, ⟨e32, e40, e48, e56,
                 e64, e72, hrsp8, hφ1, hrt1⟩, ⟨henv1, hφ1x, hrt1x, hφ64, h72', hG1, hbf, hne1, hmod1⟩, ⟨hφ2, hdi2,
                 hbf2, hne2, hfind, hrax2, hG2⟩⟩ :
                 (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
                 _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧
                 _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
             clear hnd hw0 hbal hsp hdf h14s h15s hbx hbp h12 h13 hdi hsi hdx hcx hal hrr h14 h15 hRne hus hφ hlim
               hneed h14x h15x hrsp hal0 hr hci hrl hrl' hrli hrla hro hro2 hctor hnf hnf32 hG hadr e0 e8 e16 e24 e32
               e40 e48 e56 e64 e72 hrsp8 hφ1 hrt1 henv1 hφ1x hrt1x hφ64 h72' hG1 hbf hne1 hmod1 hφ2 hdi2 hbf2 hne2
               hfind hrax2 hG2
             xrun hk
             obtain ⟨⟨hnd, hw0, hbal, hsp, hdf, h14s, h15s, hbx, hbp⟩, ⟨h12, h13, hdi, hsi, hdx, hcx, hal, hrr, h14⟩,
                 ⟨h15, hRne, hus, hφ, hlim, hneed, h14x, h15x, hrsp⟩, ⟨hal0, hr, hci, hrl, hrl', hrli, hrla, hro,
                 hro2⟩, ⟨hctor, hnf, hnf32, hG, hadr, e0, e8, e16, e24⟩, ⟨e32, e40, e48, e56, e64, e72, hrsp8, hφ1,
                 hrt1⟩, ⟨henv1, hφ1x, hrt1x, hφ64, h72', hG1, hbf, hne1, hmod1⟩, ⟨hφ2, hdi2, hbf2, hne2, hfind, hrax2,
                 hG2⟩⟩ := Ex ())
          ·
            have h5 : fld (cws2.getD o2 0) 0 8 = 5 := by
              have hb : BitVec.setWidth 8 ([cws2.getD o2 0#64].getD 0 0#64) = 5#8 := by
                first
                  | assumption
                  | (have hbt : (BitVec.setWidth 8 ([cws2.getD o2 0#64].getD 0 0#64) == 5#8) = true := by
                       assumption
                     simpa using hbt)
              have hbn := congrArg BitVec.toNat hb
              rw [zx8] at hbn
              exact hbn
            obtain ⟨cvj, cnP, nf2, ind2, hcjeq⟩ := kind5_ctor hCOK2.2.2.2.2 h5
            have hslot1 : RuleSlot (L.img x1.env) x.a.r x.a.rb x.a.ci x.a.i x.a.rl rla := by
              rw [henv1]; exact hslot
            rw [← hG2, h14x]
            xcallKW hpa with (⟨x.S, x.B, x.fe, x1, σ1, φ2, x.lo, x.lim, x.rb, rt1, x.rl,
                ⟨s2.regs.rax.toBitVec, s2.regs.rdx.toBitVec, x.a.r, rla, x.a.rb, cj, x.a.ci, x.a.i,
                  x.a.rl⟩⟩ : IArgs T PA)
              (frame := F3)
            case hmem => simp only [IAt, IbRoom, sigPA]; xent
            case h14 => exact h14x
            case h15 => exact h15x
            case hregs =>
              simp only [sigPA, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
              refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
                first | trivial | exact hbx | exact h13 | exact hbp
            case hrep => exact hrep1
            case htop => show φ2 ≤ fuelTop; lia
            case hlo => exact hlim
            case hneed =>
              show x.lo.toNat + (sigPA ndc).need + 8 ≤ s.regs.rsp.toBitVec.toNat
              simp only [sigPA]
              lia
            case hroom => exact hroom1
            case hw =>
              have hfind0 : x.fe.findV x.σ.store x.a.rl.ctor = some cj := by
                rw [← ConLecheX86.F2.Prove.Env.findV_stable hER (L.rep hrep1.2.2.1) x.a.rl.ctor]; exact hfind
              refine ⟨⟨hcr2, ⟨cvj, cnP, nf2, ind2, hcjeq⟩, hslot1⟩,
                palive_ext hext1 (hpal cj _ _ hfind0 (henv1 ▸ hcr2)), ?_⟩
              show 0 < rt1.toNat
              have := hrt1x; have := hw0; lia
            case hacc => exact hacc1
            case hracc =>
              refine ⟨hra.1, hra.2.1, hra.2.2.1, WrOK.within hra.2.2.2 ?_⟩
              have hrl1x : rt1.toNat ≤ x.rl.toNat := hroom1.le2
              have h2 := rt1.isLt
              have h3 := x.rl.isLt
              simp only [BitVec.toNat_sub]
              lia
            case hxacc => trivial
            case harea => exact harea8
            case hal => exact hal0
            case hdf => first | rfl | exact hdf | assumption
            case hend =>
              intro ra' a' s3 hg hm'
              exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKW.out_end_of T hg (by simp only [callEntry]; exact h14s)
                (by simp only [callEntry]; exact h15s) hkept (any_of (by xent) hm')))
            case hret =>
              intro s3 v3 σ3 x3 φ3 rt3 hmod3 hres3 hrep3 hgeo3 hacc3 hext3 hφ3 hext3_pk hrt3 hroom3 henv3
              dsimp only at hmod3
              simp only [sigPA, afterCall, MachineData.noMem] at hres3
              have hrt3x : rt1.toNat ≤ rt3.toNat := hrt3
              have hrl3x : rt3.toNat ≤ x.rl.toNat := hroom3.le2
              have hgeo13 : IGeom T x.x x3 := igeom_trans hgeo1 hgeo3
              have hext13 : x.σ.store.Ext σ3.store := hext1.trans hext3
              have hext13_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext3 hext1_pk hext3_pk)
              have hφ3y : φ3 ≤ φ2 := hφ3
              have hφ3x : φ3 ≤ x.φ := by lia
              have henv13 : x3.env = x.x.env := by rw [henv3, henv1]
              have hmod3' : ∀ v, (@iotaPartsAtF2 RState T.I cj.cv (PA.cnP cj) (IR.mI x.a.ci) (IR.rP x.a.ci)
                  x.a.rl) σ1 = .ok (v, σ3) → (@iotaPartsAtF2 RState T.I cvj cnP (IR.mI x.a.ci)
                  (IR.rP x.a.ci) x.a.rl) σ1 = .ok (v, σ3) := by
                intro v h
                rw [hcjeq] at h
                exact h
              have hfind' : x.fe.findV σ1.store x.a.rl.ctor = some (.ctorInfo cvj cnP nf2 ind2) := by
                rw [hfind, hcjeq]
              simp only [IAt, IbRoom, sigPA]
              rw [← h14x]
              try dsimp only
              xstep 7
              rotate_right 1
              all_goals try
                (show X86WP.ExitS _ _ _ _
                 have Ex := fun (_ : Unit) => (⟨⟨hnd, hw0, hbal, hsp, hdf, h14s, h15s, hbx, hbp⟩, ⟨h12, h13, hdi, hsi,
                     hdx, hcx, hal, hrr, h14⟩, ⟨h15, hRne, hus, hφ, hlim, hneed, h14x, h15x, hrsp⟩, ⟨hal0, hr, hci,
                     hrl, hrl', hrli, hrla, hro, hro2⟩, ⟨hctor, hnf, hnf32, hG, hadr, e0, e8, e16, e24⟩, ⟨e32, e40,
                     e48, e56, e64, e72, hrsp8, hφ1, hrt1⟩, ⟨henv1, hφ1x, hrt1x, hφ64, h72', hG1, hbf, hne1, hmod1⟩,
                     ⟨hφ2, hdi2, hbf2, hne2, hfind, hrax2, hG2, h5, hcjeq⟩, ⟨hmod3, hφ3, hrt3, henv3, hrt3x, hrl3x,
                     hφ3y, hφ3x, henv13, hfind'⟩⟩ :
                     (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧
                     _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧
                     _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
                     ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
                 clear hnd hw0 hbal hsp hdf h14s h15s hbx hbp h12 h13 hdi hsi hdx hcx hal hrr h14 h15 hRne hus hφ hlim
                   hneed h14x h15x hrsp hal0 hr hci hrl hrl' hrli hrla hro hro2 hctor hnf hnf32 hG hadr e0 e8 e16 e24
                   e32 e40 e48 e56 e64 e72 hrsp8 hφ1 hrt1 henv1 hφ1x hrt1x hφ64 h72' hG1 hbf hne1 hmod1 hφ2 hdi2 hbf2
                   hne2 hfind hrax2 hG2 h5 hcjeq hmod3 hφ3 hrt3 henv3 hrt3x hrl3x hφ3y hφ3x henv13 hfind'
                 xrun hk
                 obtain ⟨⟨hnd, hw0, hbal, hsp, hdf, h14s, h15s, hbx, hbp⟩, ⟨h12, h13, hdi, hsi, hdx, hcx, hal, hrr,
                     h14⟩, ⟨h15, hRne, hus, hφ, hlim, hneed, h14x, h15x, hrsp⟩, ⟨hal0, hr, hci, hrl, hrl', hrli, hrla,
                     hro, hro2⟩, ⟨hctor, hnf, hnf32, hG, hadr, e0, e8, e16, e24⟩, ⟨e32, e40, e48, e56, e64, e72,
                     hrsp8, hφ1, hrt1⟩, ⟨henv1, hφ1x, hrt1x, hφ64, h72', hG1, hbf, hne1, hmod1⟩, ⟨hφ2, hdi2, hbf2,
                     hne2, hfind, hrax2, hG2, h5, hcjeq⟩, ⟨hmod3, hφ3, hrt3, henv3, hrt3x, hrl3x, hφ3y, hφ3x, henv13,
                     hfind'⟩⟩ := Ex ())
              ·
                have hbf3 : (s3.regs.rax.toBitVec == 0#64) = false := by assumption
                have hne3 : ¬ (s3.regs.rax.toBitVec = 0#64) := by simpa using hbf3
                obtain ⟨p, pd, hsome3⟩ : ∃ p pd, v3 = some (p, pd) := by
                  cases v3 with
                  | none => exact absurd (hres3.1.mpr rfl) hne3
                  | some q => exact ⟨q.1, q.2, rfl⟩
                subst hsome3
                try dsimp only
                simp only [RoomWords]
                refine wpS_conseq (M' := SepProp.Satisfies ((∃∗ ws2 : List (BitVec 64),
                    ⌜PartsIn rt1 ws2 s3.regs.rax.toBitVec.toNat p pd⌝ ∗
                      (⌜rt3.toNat = rt1.toNat + 8 * ws2.length⌝ ∗ (rt1 ↦₆₄* ws2))) ∗ ?Rest2))
                  (fun m hm => SepProp.Satisfies.mono (by xent) hm) ?_
                refine wpS_openRoom (fun ws2 hP2 hL2 => ?_)
                have hki3 : KindAt cws2 clim2 o2 (.ctorInfo cvj cnP nf2 ind2) := by
                  rw [← hcjeq]; exact hCOK2.2.2.2.2
                have hnp : fld (cws2.getD (o2 + 3) 0) 0 32 = cnP := hki3.2.2.1
                have hcnP : cnP < 2 ^ 32 := by rw [← hnp]; exact fld_lt _ _
                have ecj : s2.regs.rax.toBitVec + 24#64 =
                    s2.regs.rdx.toBitVec + BitVec.ofNat 64 (8 * (o2 + 3)) := by
                  rw [hrax2, BitVec.add_assoc, BitVec.ofNat_add_ofNat,
                    show 8 * o2 + 24 = 8 * (o2 + 3) from by lia]
                have hrdc3 : RdOK (s2.regs.rax.toBitVec + 24#64) 4 := by
                  rw [ecj]
                  refine RdOK.within_wr hwc2 ?_
                  rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]
                  have := hCOK2.1
                  lia
                have ho3 : o2 + 3 + 1 ≤ cws2.length := by have := hCOK2.1; lia
                have hA3 : Area (L.img x3.env) s2.regs.rdx.toBitVec cws2 clim2 := by rw [henv3]; exact hA2
                obtain ⟨G3, hG3⟩ := kcells_words T L (S := s.regs.r14.toBitVec) (B := x.B) (x := x3) hA3
                  (o2 + 3) 1 ho3
                rw [take_drop_one _ _ ho3] at hG3
                rw [hG3]
                refine wpS_rdl' (a := s2.regs.rdx.toBitVec + BitVec.ofNat 64 (8 * (o2 + 3)))
                  (ws := [cws2.getD (o2 + 3) 0#64]) (by xent) 0 (by simp) .W32
                  (addr := s2.regs.rax.toBitVec + 24#64) (by rw [ecj]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (fun hrd => ?_)
                xstep 2
                have hrt1w : x.rt + BitVec.ofNat 64 (8 * ws1.length) = rt1 := by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
                  have := rt1.isLt
                  have := x.rt.isLt
                  lia
                rw [← hG3, h14x]
                xcallKW hpr with (⟨x.S, x.B, x.fe, x3, σ3, φ3, x.lo, x.lim, x.rb, rt3, x.rl,
                    ⟨x.a.r, rla, x.rt, ws1 ++ ws2, x.a.base, x.a.ws, s1.regs.rax.toBitVec.toNat,
                      s3.regs.rax.toBitVec.toNat, cnP, x.a.ci, x.a.rl, p', p, pd⟩⟩ : IArgs T PR)
                  (frame := F4)
                case hmem =>
                  simp only [IAt, IbRoom, sigPR]
                  rw [X86WP.Heap.WordList.words_append, hrt1w]
                  xent
                case h14 => exact h14x
                case h15 => exact h15x
                case hregs =>
                  simp only [sigPR, PR.regsA, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
                  refine ⟨⟨?_, ?_, ?_, ?_, ?_, hcnP,
                    partsInG_of_partsOfIn_recIn (PartsOfIn_append_left hP1) hIn
                      (partsOf_us_params T hmod1).2,
                    PartsIn_append_right hL1 hP2⟩,
                    ⟨hroom.al_top,
                      room_seg_len_lt hrbsz hroom hroom3 (by rw [List.length_append]; lia)⟩,
                    ⟨hbal, hwslen⟩,
                    ⟨(fun h hh => LiveE.ext hext3 ((hres1.2 p' rfl).1 h hh)),
                      (hres3.2 p pd rfl).1, (hres3.2 p pd rfl).2.1⟩,
                    ⟨(by rw [(partsOf_us_params T hmod1).1]; exact hus), (hres3.2 p pd rfl).2.2⟩,
                    LiveE.ext hext13 hctyp⟩ <;>
                    first
                      | trivial
                      | exact hbx
                      | exact h13
                      | rfl
                      | (rw [zx32]; exact hnp)
                      | (rw [fld_lo]; exact hnp)
                case hrep => exact hrep3
                case htop => show φ3 ≤ fuelTop; lia
                case hlo => exact hlim
                case hneed =>
                  show x.lo.toNat + (sigPR ndc).need + 8 ≤ s.regs.rsp.toBitVec.toNat
                  simp only [sigPR]
                  lia
                case hroom => exact hroom3
                case hw => exact ⟨x.a.rb, x.a.i, by rw [henv3, henv1]; exact hslot⟩
                case hacc => exact hacc3
                case hracc =>
                  refine ⟨hra.1, hra.2.1, hra.2.2.1, WrOK.within hra.2.2.2 ?_⟩
                  have h2 := rt3.isLt
                  have h3 := x.rl.isLt
                  simp only [BitVec.toNat_sub]
                  lia
                case hxacc =>
                  refine ⟨?_, hxa⟩
                  show RdOK x.rt (8 * (ws1 ++ ws2).length)
                  refine RdOK.within_wr hra.2.2.2 ?_
                  rw [BitVec.sub_self, BitVec.toNat_zero, List.length_append]
                  lia
                case harea => exact harea8
                case hal => exact hal0
                case hdf => first | rfl | exact hdf | assumption
                case hend =>
                  intro ra' a' s4 hg hm'
                  exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKW.out_end_of T hg (by simp only [callEntry]; exact h14s)
                    (by simp only [callEntry]; exact h15s) hkept (any_of (by xent) hm')))
                case hret =>
                  intro s4 v4 σ4 x4 φ4 rt4 hmod4 hres4 hrep4 hgeo4 hacc4 hext4 hφ4 hext4_pk hrt4 hroom4 henv4
                  dsimp only at hmod4
                  simp only [sigPR, afterCall, MachineData.noMem] at hres4
                  have hrt4x : rt3.toNat ≤ rt4.toNat := hrt4
                  have hrl4x : rt4.toNat ≤ x.rl.toNat := hroom4.le2
                  have hgeo14 : IGeom T x.x x4 := igeom_trans hgeo13 hgeo4
                  have hext14 : x.σ.store.Ext σ4.store := hext13.trans hext4
                  have hext14_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext13 hext4 hext13_pk hext4_pk)
                  have hφ4y : φ4 ≤ φ3 := hφ4
                  have hφ4x : φ4 ≤ x.φ := by lia
                  have henv14 : x4.env = x.x.env := by rw [henv4, henv13]
                  simp only [IAt, IbRoom, sigPR]
                  rw [← h14x]
                  try dsimp only
                  have E6 := fun (_ : Unit) => (⟨⟨hbal, hsp, hdf, h14s, h15s, hbx, hbp, h13, hal⟩, ⟨hrr, h14, h15,
                      hRne, h14x, h15x, hal0, hr, hci⟩, ⟨hrl, hrl', hrli, hrla, hro, hctor, hnf, hG, hadr⟩, ⟨e0, e8,
                      e16, e24, e32, e40, e48, e56, e64⟩, ⟨e72, hrsp8, henv1, hG1, hbf, hne1, hmod1, hdi2, hbf2⟩,
                      ⟨hne2, hfind, hrax2, hG2, h5, hcjeq, henv3, henv13, hfind'⟩, ⟨hbf3, hne3, hmod3, hnp, ecj, hG3,
                      hmod4, henv4, henv14⟩⟩ :
                      (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧
                      _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_
                      ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
                  clear hbal hsp hdf h14s h15s hbx hbp h13 hal hrr h14 h15 hRne h14x h15x hal0 hr hci hrl hrl' hrli
                    hrla hro hctor hnf hG hadr e0 e8 e16 e24 e32 e40 e48 e56 e64 e72 hrsp8 henv1 hG1 hbf hne1 hmod1
                    hdi2 hbf2 hne2 hfind hrax2 hG2 h5 hcjeq henv3 henv13 hfind' hbf3 hne3 hmod3 hnp ecj hG3 hmod4
                    henv4 henv14
                  xrun hk
                  all_goals obtain ⟨⟨hbal, hsp, hdf, h14s, h15s, hbx, hbp, h13, hal⟩, ⟨hrr, h14, h15, hRne, h14x,
                              h15x, hal0, hr, hci⟩, ⟨hrl, hrl', hrli, hrla, hro, hctor, hnf, hG, hadr⟩, ⟨e0, e8, e16,
                              e24, e32, e40, e48, e56, e64⟩, ⟨e72, hrsp8, henv1, hG1, hbf, hne1, hmod1, hdi2, hbf2⟩,
                              ⟨hne2, hfind, hrax2, hG2, h5, hcjeq, henv3, henv13, hfind'⟩, ⟨hbf3, hne3, hmod3, hnp,
                              ecj, hG3, hmod4, henv4, henv14⟩⟩ := E6 ()
                  xend
                  refine ConLecheX86.F2.Prove.F11.ibKW.out_ret T v4 σ4 x4 φ4 x.rt ?_ (by first | rfl | exact hdf | assumption)
                    ⟨rfl, rfl, rfl, rfl, h14s, h15s⟩ ?_
                    ⟨⟨?_, (by first | exact hres4 | assumption | simpa using hres4), hrep4, hgeo14, hacc4,
                      hext14, hφ4x, hext14_pk, Nat.le_refl _, hroom⟩, henv14⟩ ?_
                  · show s.regs.rsp.toBitVec + 80#64 = t.regs.rsp.toBitVec + 8#64
                    rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
                  · exact hkept
                  · show @ruleReadsF2 RState T.I _ _ x.a.rr _ _ _ _ _ = _
                    rw [hrr, rr_rel T hmod1 hfind' (hmod3' (some (p, pd)) hmod3)]
                    exact hmod4
                  ·
                    have hmr := sat_words_region (ad := x.rt) (ws := ws1 ++ ws2)
                      (n := rt3.toNat - x.rt.toNat) (by xent)
                      (by rw [List.length_append]; lia)
                      (by rw [List.length_append]; have := rt3.isLt; lia) hm
                    have hmr2 := sat_cell_region (a := s.regs.rsp.toBitVec + 8#64) (by xent) hmr
                    have hmr3 := sat_cell_region (a := s.regs.rsp.toBitVec + 16#64) (by xent) hmr2
                    rw [frame9 h72', e0, e8, e16, e24, e32, e40, e48, e56, e64, e72]
                    simp only [IbRoom, sigRR, pure_true, emp_sepConj]
                    rw [room2 (show x.rt.toNat ≤ rt3.toNat by lia) hrt4x hrl4x, ← h14x]
                    try dsimp only
                    xsep hmr3
              ·
                have hnone3 : v3 = none := hres3.1.mp (by assumption)
                subst hnone3
                try dsimp only
                have E7 := fun (_ : Unit) => (⟨⟨hbal, hsp, hdf, h14s, h15s, hbx, hbp, h13, hal⟩, ⟨hrr, h14, h15, hRne,
                    h14x, h15x, hal0, hr, hci⟩, ⟨hrl, hrl', hrli, hrla, hro, hctor, hnf, hG, hadr⟩, ⟨e0, e8, e16, e24,
                    e32, e40, e48, e56, e64⟩, ⟨e72, hrsp8, henv1, hG1, hbf, hne1, hmod1, hdi2, hbf2⟩, ⟨hne2, hfind,
                    hrax2, hG2, h5, hcjeq, henv3, henv13, hfind', hmod3⟩⟩ :
                    (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
                    ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _
                    ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
                clear hbal hsp hdf h14s h15s hbx hbp h13 hal hrr h14 h15 hRne h14x h15x hal0 hr hci hrl hrl' hrli hrla
                  hro hctor hnf hG hadr e0 e8 e16 e24 e32 e40 e48 e56 e64 e72 hrsp8 henv1 hG1 hbf hne1 hmod1 hdi2 hbf2
                  hne2 hfind hrax2 hG2 h5 hcjeq henv3 henv13 hfind' hmod3
                xrun hk
                all_goals obtain ⟨⟨hbal, hsp, hdf, h14s, h15s, hbx, hbp, h13, hal⟩, ⟨hrr, h14, h15, hRne, h14x, h15x,
                            hal0, hr, hci⟩, ⟨hrl, hrl', hrli, hrla, hro, hctor, hnf, hG, hadr⟩, ⟨e0, e8, e16, e24,
                            e32, e40, e48, e56, e64⟩, ⟨e72, hrsp8, henv1, hG1, hbf, hne1, hmod1, hdi2, hbf2⟩, ⟨hne2,
                            hfind, hrax2, hG2, h5, hcjeq, henv3, henv13, hfind', hmod3⟩⟩ := E7 ()
                xend
                refine ConLecheX86.F2.Prove.F11.ibKW.out_ret T false σ3 x3 φ3 x.rt ?_ (by first | rfl | exact hdf | assumption)
                  ⟨rfl, rfl, rfl, rfl, h14s, h15s⟩ ?_
                  ⟨⟨?_, rfl, hrep3, hgeo13, hacc3, hext13, hφ3x, hext13_pk, Nat.le_refl _, hroom⟩, henv13⟩ ?_
                · show s.regs.rsp.toBitVec + 80#64 = t.regs.rsp.toBitVec + 8#64
                  rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
                · exact hkept
                · show @ruleReadsF2 RState T.I _ _ x.a.rr _ _ _ _ _ = _
                  rw [hrr]
                  exact rr_at_none T hmod1 hfind' (hmod3' none hmod3)
                · have hmr := sat_words_region (ad := x.rt) (ws := ws1) (n := rt1.toNat - x.rt.toNat) (by xent)
                    (by lia) (by have := rt1.isLt; lia) hm
                  have hmr2 := sat_cell_region (a := s.regs.rsp.toBitVec + 8#64) (by xent) hmr
                  have hmr3 := sat_cell_region (a := s.regs.rsp.toBitVec + 16#64) (by xent) hmr2
                  rw [frame9 h72', e0, e8, e16, e24, e32, e40, e48, e56, e64, e72]
                  simp only [IbRoom, sigRR, pure_true, emp_sepConj]
                  rw [room2 hrt1x hrt3x hrl3x, ← h14x]
                  try dsimp only
                  xsep hmr3
          ·
            have hb5 : (BitVec.setWidth 8 ([cws2.getD o2 0#64].getD 0 0#64) == 5#8) = false := by assumption
            have hne5 : ¬ (BitVec.setWidth 8 (cws2.getD o2 0#64) = 5#8) := by simpa using hb5
            have hnc : ∀ cvj cnP nf ind, cj ≠ .ctorInfo cvj cnP nf ind := by
              intro cvj cnP nf ind hcon
              refine hne5 ?_
              have hki := hCOK2.2.2.2.2
              rw [hcon] at hki
              apply BitVec.eq_of_toNat_eq
              rw [zx8]
              exact hki.1
            have E8 := fun (_ : Unit) => (⟨⟨hbal, hsp, hdf, h14s, h15s, hbx, hbp, h13, hal⟩, ⟨hrr, h14, h15, hRne,
                h14x, h15x, hal0, hr, hci⟩, ⟨hrl, hrl', hrli, hrla, hro, hctor, hnf, hG, hadr⟩, ⟨e0, e8, e16, e24,
                e32, e40, e48, e56, e64⟩, ⟨e72, hrsp8, henv1, hG1, hbf, hne1, hmod1, hdi2, hbf2⟩, ⟨hne2, hfind, hrax2,
                hG2, hb5, hne5⟩⟩ :
                (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
                ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _
                ∧ _ ∧ _))
            clear hbal hsp hdf h14s h15s hbx hbp h13 hal hrr h14 h15 hRne h14x h15x hal0 hr hci hrl hrl' hrli hrla hro
              hctor hnf hG hadr e0 e8 e16 e24 e32 e40 e48 e56 e64 e72 hrsp8 henv1 hG1 hbf hne1 hmod1 hdi2 hbf2 hne2
              hfind hrax2 hG2 hb5 hne5
            xrun hk
            all_goals obtain ⟨⟨hbal, hsp, hdf, h14s, h15s, hbx, hbp, h13, hal⟩, ⟨hrr, h14, h15, hRne, h14x, h15x,
                        hal0, hr, hci⟩, ⟨hrl, hrl', hrli, hrla, hro, hctor, hnf, hG, hadr⟩, ⟨e0, e8, e16, e24, e32,
                        e40, e48, e56, e64⟩, ⟨e72, hrsp8, henv1, hG1, hbf, hne1, hmod1, hdi2, hbf2⟩, ⟨hne2, hfind,
                        hrax2, hG2, hb5, hne5⟩⟩ := E8 ()
            xend
            refine ConLecheX86.F2.Prove.F11.ibKW.out_ret T false σ1 x1 φ2 x.rt ?_ (by first | rfl | exact hdf | assumption)
              ⟨rfl, rfl, rfl, rfl, h14s, h15s⟩ ?_
              ⟨⟨?_, rfl, hrep1, hgeo1, hacc1, hext1, (by lia), hext1_pk, Nat.le_refl _, hroom⟩, henv1⟩ ?_
            · show s.regs.rsp.toBitVec + 80#64 = t.regs.rsp.toBitVec + 8#64
              rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
            · exact hkept
            · show @ruleReadsF2 RState T.I _ _ x.a.rr _ _ _ _ _ = _
              rw [hrr]
              exact rr_find_other T hmod1 hfind hnc
            · have hmr := sat_words_region (ad := x.rt) (ws := ws1) (n := rt1.toNat - x.rt.toNat) (by xent)
                (by lia) (by have := rt1.isLt; lia) hm
              rw [frame9 h72', e0, e8, e16, e24, e32, e40, e48, e56, e64, e72]
              simp only [IbRoom, sigRR, pure_true, emp_sepConj]
              rw [room1 hrt1x hroom1.le2, ← h14x, hG2]
              try dsimp only
              have hmr2 := sat_cell_region (a := s.regs.rsp.toBitVec + 8#64) (by xent) hmr
              xsep hmr2
        ·
          have hz : (afterCall s s2).regs.rax.toBitVec = 0#64 := by assumption
          have hfind : x.fe.findV σ1.store x.a.rl.ctor = none := by
            cases hf : x.fe.findV σ1.store x.a.rl.ctor with
            | none => rfl
            | some c =>
              exfalso
              rw [hf] at hans
              exact absurd hz (ConLecheX86.F2.Prove.Env.CRecAt.rax_ne_zero (L.rep hrep1.2.2.1) hans)
          have E9 := fun (_ : Unit) => (⟨⟨hbal, hsp, hdf, h14s, h15s, hbx, hbp, h13, hal⟩, ⟨hrr, h14, h15, hRne, h14x,
              h15x, hal0, hr, hci⟩, ⟨hrl, hrl', hrli, hrla, hro, hctor, hnf, hG, hadr⟩, ⟨e0, e8, e16, e24, e32, e40,
              e48, e56, e64⟩, ⟨e72, hrsp8, henv1, hG1, hbf, hne1, hmod1, hdi2, hz, hfind⟩⟩ :
              (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
              _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
          clear hbal hsp hdf h14s h15s hbx hbp h13 hal hrr h14 h15 hRne h14x h15x hal0 hr hci hrl hrl' hrli hrla hro
            hctor hnf hG hadr e0 e8 e16 e24 e32 e40 e48 e56 e64 e72 hrsp8 henv1 hG1 hbf hne1 hmod1 hdi2 hz hfind
          xrun hk
          all_goals obtain ⟨⟨hbal, hsp, hdf, h14s, h15s, hbx, hbp, h13, hal⟩, ⟨hrr, h14, h15, hRne, h14x, h15x, hal0,
                      hr, hci⟩, ⟨hrl, hrl', hrli, hrla, hro, hctor, hnf, hG, hadr⟩, ⟨e0, e8, e16, e24, e32, e40, e48,
                      e56, e64⟩, ⟨e72, hrsp8, henv1, hG1, hbf, hne1, hmod1, hdi2, hz, hfind⟩⟩ := E9 ()
          xend
          refine ConLecheX86.F2.Prove.F11.ibKW.out_ret T false σ1 x1 φ2 x.rt ?_ (by first | rfl | exact hdf | assumption)
            ⟨rfl, rfl, rfl, rfl, h14s, h15s⟩ ?_
            ⟨⟨?_, rfl, hrep1, hgeo1, hacc1, hext1, (by lia), hext1_pk, Nat.le_refl _, hroom⟩, henv1⟩ ?_
          · show s.regs.rsp.toBitVec + 80#64 = t.regs.rsp.toBitVec + 8#64
            rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          · exact hkept
          · show @ruleReadsF2 RState T.I _ _ x.a.rr _ _ _ _ _ = _
            rw [hrr]
            exact rr_find_none T hmod1 hfind
          · have hmr := sat_words_region (ad := x.rt) (ws := ws1) (n := rt1.toNat - x.rt.toNat) (by xent)
              (by lia) (by have := rt1.isLt; lia) hm
            rw [frame9 h72', e0, e8, e16, e24, e32, e40, e48, e56, e64, e72]
            simp only [IbRoom, sigRR, pure_true, emp_sepConj]
            rw [room1 hrt1x hroom1.le2, ← h14x]
            try dsimp only
            have hmr2 := sat_cell_region (a := s.regs.rsp.toBitVec + 8#64) (by xent) hmr
            xsep hmr2
    ·
      have hnone : v1 = none := hres1.1.mp (by assumption)
      subst hnone
      have E10 := fun (_ : Unit) => (⟨⟨hbal, hsp, hdf, h14s, h15s, hbx, hbp, h13, hal⟩, ⟨hrr, h14, h15, hRne, h14x,
          h15x, hal0, hr, hci⟩, ⟨hrl, hrl', hrli, hrla, hro, hctor, hnf, hG, hadr⟩, ⟨e0, e8, e16, e24, e32, e40, e48,
          e56, e64⟩, ⟨e72, hrsp8, henv1, hG1, hmod1⟩⟩ :
          (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
          _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _))
      clear hbal hsp hdf h14s h15s hbx hbp h13 hal hrr h14 h15 hRne h14x h15x hal0 hr hci hrl hrl' hrli hrla hro hctor
        hnf hG hadr e0 e8 e16 e24 e32 e40 e48 e56 e64 e72 hrsp8 henv1 hG1 hmod1
      xrun hk
      all_goals obtain ⟨⟨hbal, hsp, hdf, h14s, h15s, hbx, hbp, h13, hal⟩, ⟨hrr, h14, h15, hRne, h14x, h15x, hal0, hr,
                  hci⟩, ⟨hrl, hrl', hrli, hrla, hro, hctor, hnf, hG, hadr⟩, ⟨e0, e8, e16, e24, e32, e40, e48, e56,
                  e64⟩, ⟨e72, hrsp8, henv1, hG1, hmod1⟩⟩ := E10 ()
      xend
      refine ConLecheX86.F2.Prove.F11.ibKW.out_ret T false σ1 x1 φ1 x.rt ?_ (by first | rfl | exact hdf | assumption)
        ⟨rfl, rfl, rfl, rfl, h14s, h15s⟩ ?_
        ⟨⟨?_, rfl, hrep1, hgeo1, hacc1, hext1, hφ1, hext1_pk, Nat.le_refl _, hroom⟩, henv1⟩ ?_
      · show s.regs.rsp.toBitVec + 80#64 = t.regs.rsp.toBitVec + 8#64
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · exact hkept
      · show @ruleReadsF2 RState T.I _ _ x.a.rr _ _ _ _ _ = _
        rw [hrr]
        exact rr_of_none T hmod1
      ·
        have hrteq : rt1 = x.rt := sat_pure (by xent) hm
        subst hrteq
        rw [frame9 h72', e0, e8, e16, e24, e32, e40, e48, e56, e64, e72]
        simp only [IbRoom, sigRR, pure_true, emp_sepConj]
        simp only [eq_self_iff_true, pure_true, sepConj_emp, emp_sepConj] at hm
        try dsimp only at hm
        rw [hG1, ← h14x]
        xsep hm

end Chain

end ConLecheX86.F2.Prove.F11.Iota.RuleReads
