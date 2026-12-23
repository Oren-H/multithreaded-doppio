import ConLecheX86.Prove.F11.Blk.CrecDecode
import ConLecheX86.Prove.F11.Blk.CrecLaidFire
import ConLecheX86.Prove.Env.Laid

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G2
open ConLecheX86.Prove.Env (EnvImg CRecOK ListAt listWords crecSize c5Of kindOf tableAt
  tableWords AgreeBelow)
open ConLecheX86.Prove.Env.Halves (halves join32 length_halves u32At_join32 append_toNat)
open ConLecheX86.Prove.Env.Laid (InTile KTails TailsApart TailsIn tailRuns RunsApart TRun listRun FireWalked
  fireExtent fireBase rulesExtent fireWords)

namespace ConLecheX86.Prove.F11.Blk

namespace CrecLaid

open CrecDecode

theorem inTile_of {ws : List (BitVec 64)} {o p n : Nat} (h1 : o + 6 ≤ p) (h2 : p + n ≤ o + crecSize ws o) :
    InTile ws o p n :=
  Or.inr (Or.inr ⟨h1, h2⟩)

/-- Two runs, the first ending at or before the second's start, are apart. -/
theorem apart_le {a b : TRun} (h : a.p + a.n ≤ b.p) : RunsApart a b :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))

/-- A run of no words is apart from every run. -/
theorem apart_n0 {a b : TRun} (h : b.n = 0) : RunsApart a b :=
  Or.inr (Or.inr (Or.inl h))

/-- A run at word 0 is apart from every run (the view's "absent"). -/
theorem apart_p0 {a b : TRun} (h : b.p = 0) : RunsApart a b :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))

end CrecLaid

open CrecDecode CrecLaid in
/-- **The made CREC keeps to its tile** (`Laid.TailsIn`), with the REC fire clauses of `KTails` as the hypothesis
`hfire`. The hypotheses are `made_of_spec'`'s. -/
theorem crec_tailsIn (x : CmE) (ar : Bool) (g : CmG) (hD : DescAtA ar x.b x.R x.W x.dw x.tb x.fv x.c) (hG : GOK x g)
    (ws : List (BitVec 64)) (o : Nat) (hroom : o + szOf x ar g ≤ ws.length) (hcap : ws.length < 2 ^ 32)
    (hfire : ∀ cv mI rP isK rules, x.c = .recInfo cv mI rP isK rules →
      (∀ i (hi : i < rules.length), InTile (crecImg x ar g ws o) o
        (fld ((crecImg x ar g ws o).getD (fld ((crecImg x ar g ws o).getD (o + 4) 0) 32 32 + 2 * i + 1) 0) 32 32)
        (fireWords rules[i].fire)) ∧
      (FireWalked (crecImg x ar g ws o) o →
        InTile (crecImg x ar g ws o) o (fireExtent (crecImg x ar g ws o) o).1
          (fireExtent (crecImg x ar g ws o) o).2)) :
    TailsIn (crecImg x ar g ws o) o x.c := by
  have hb := bounds_of x ar g hD hG
  have hlen := tailOut_length' x ar g o hb
  have h6 : 6 ≤ szOf x ar g := by have := szOf_ge x ar g; omega
  have hsz : o + szOf x ar g < 2 ^ 32 := by omega
  have hHl : (hdrOut x ar g o (szOf x ar g)).length = 6 := rfl
  obtain ⟨hH, hW, hS⟩ := img_parts (ws.take o) (hdrOut x ar g o (szOf x ar g)) (ws.drop (o + szOf x ar g))
    (tailOut x ar g o) o (by rw [List.length_take]; omega) hHl (by omega)
  unfold crecImg at hfire ⊢
  generalize ws.take o ++ hdrOut x ar g o (szOf x ar g) ++ join32 (tailOut x ar g o) ++
    ws.drop (o + szOf x ar g) = ws' at hH hW hS hfire ⊢
  have hDG := descA_G hD
  obtain ⟨h0, h1, _, _, h4, h5⟩ := hdr_words hH
  have hcs : crecSize ws' o = szOf x ar g := by
    unfold crecSize; rw [h0, fld_pack_hi (Nat.mod_lt _ (by decide)) (by omega)]
  have hp1 : fld (ws'.getD (o + 1) 0) 32 32 = o + 6 := by
    rw [h1, fld_pack_hi (Nat.mod_lt _ (by decide)) (by omega)]
  have hL1 : LpsAt x.c.cv.lps g.lw := hG.1
  have hlw : listWords x.c.cv.lps.length = lw2 (cntW g.lw) := by
    rw [cntW_of_lps hL1]; simp only [listWords, lw2]
  have hge := szOf_ge x ar g
  have e1 := listOut_length _ (lps_bound hL1)
  have hoA : offA g o = o + 6 + lw2 (cntW g.lw) := by unfold offA; rw [e1]; omega
  have hcommon : 6 ≤ crecSize ws' o ∧
      InTile ws' o (fld (ws'.getD (o + 1) 0) 32 32) (listWords x.c.cv.lps.length) :=
    ⟨by omega, inTile_of (by omega) (by rw [hp1, hlw, hcs]; omega)⟩
  refine ⟨hcommon.1, hcommon.2, ?_⟩
  unfold GOK at hG
  rcases hc : x.c with cv | cv | cv | ⟨cv, caps⟩ | ⟨cv, nP, nF, T⟩ | ⟨cv, mI, rP, isK, rules⟩
  · rw [hc] at hDG; exact hDG.elim
  · rw [hc] at hDG; exact hDG.elim
  · rw [hc] at hDG; exact hDG.elim
  ·
    rw [hc] at hDG hG
    have hlw' : listWords cv.lps.length = lw2 (cntW g.lw) := by rw [hc] at hlw; exact hlw
    obtain ⟨_, hLa, hLc, htw0⟩ := hG
    have hDG0 := hDG
    obtain ⟨_, hV, _⟩ := hDG
    have hk : kindB x = 4 := kindB_ind hV
    rw [ite_eq_left hk] at h4
    have ea := listOut_length _ (lps_bound hLa)
    have ec := listOut_length _ (lps_bound hLc)
    have hoC : offC g o = offA g o + lw2 (cntW g.aw) := by unfold offC; rw [ea]; omega
    have hoT : offT g o = offC g o + lw2 (cntW g.cw) := by unfold offT; rw [ec]; omega
    have hszv : szOf x ar g = 6 + lw2 (cntW g.lw) + (lw2 (cntW g.aw) + lw2 (cntW g.cw) +
        (if hasTab x ar then (nFld g + 5) / 2 else 0)) := by unfold szOf; rw [ite_eq_left hk]
    have hca := cntW_of_lps hLa
    have hcc := cntW_of_lps hLc
    have hwa : listWords caps.all.length = lw2 (cntW g.aw) := by rw [hca]; simp only [listWords, lw2]
    have hwc : listWords caps.ctors.length = lw2 (cntW g.cw) := by rw [hcc]; simp only [listWords, lw2]
    have hTle : offT g o ≤ o + szOf x ar g := by
      have : 0 ≤ (if hasTab x ar then (nFld g + 5) / 2 else 0) := Nat.zero_le _
      omega
    have hp4a : fld (ws'.getD (o + 4) 0) 0 32 = offA g o := by rw [h4, fld_pack_lo (by omega) (by omega)]
    have hp4c : fld (ws'.getD (o + 4) 0) 32 32 = offC g o := by rw [h4, fld_pack_hi (by omega) (by omega)]
    have hc5 : c5Of ws' o = 0 ∨ (c5Of ws' o = offT g o ∧
        c5Of ws' o + tableWords (fld (ws'.getD (c5Of ws' o) 0) 32 32) ≤ o + crecSize ws' o) := by
      rcases htb : x.tb with _ | t
      · rw [htb] at hD
        left
        unfold c5Of; rw [h5, tab_none hD]; exact fld_zero 0 32
      · rw [htb] at hD
        obtain ⟨har, _, h6'⟩ := tab_some hD
        have hT : hasTab x ar = true := (hasTab_iff x ar).2 ⟨hk, har, h6'⟩
        have htw : TabW g.tw (.indInfo cv caps) t := by
          have h := htw0; rw [htb] at h; exact h
        obtain ⟨_, _, hle, hnf, _⟩ := tab_ok x ar g o ws' cv caps t hDG0 hT htw (by rw [hc] at hL1; exact hL1) hLa hLc hsz hH hS hW
        right
        have he : c5Of ws' o = offT g o := by
          unfold c5Of; rw [h5, ite_eq_left hT, fld_ofNat (by omega)]; omega
        refine ⟨he, ?_⟩
        have hnf' : fld (ws'.getD (c5Of ws' o) 0) 32 32 = t.numFields := hnf
        rw [hnf', hcs]; exact hle
    refine ⟨⟨inTile_of (by rw [hp4a]; omega) (by rw [hp4a, hwa, hcs]; omega),
      inTile_of (by rw [hp4c]; omega) (by rw [hp4c, hwc, hcs]; omega), fun hne => ?_⟩, ?_⟩
    · rcases hc5 with h | ⟨he, hle⟩
      · exact absurd h hne
      · exact inTile_of (by rw [he]; omega) hle
    · simp only [TailsApart, tailRuns, listRun, hp1, hp4a, hp4c, hlw', hwa, hwc]
      have hr4 : ∀ a : TRun, a.p + a.n ≤ offT g o → RunsApart a
          ⟨c5Of ws' o, if c5Of ws' o = 0 then 0 else tableWords (fld (ws'.getD (c5Of ws' o) 0) 32 32), true⟩ := by
        intro a ha
        rcases hc5 with h | ⟨he, _⟩
        · exact apart_p0 h
        · exact apart_le (by rw [he]; exact ha)
      refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
        (List.Pairwise.cons (fun _ h => absurd h List.not_mem_nil) List.Pairwise.nil)))
      · intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl
        · exact apart_le (by show o + 6 + lw2 (cntW g.lw) ≤ offA g o; omega)
        · exact apart_le (by show o + 6 + lw2 (cntW g.lw) ≤ offC g o; omega)
        · exact hr4 _ (by show o + 6 + lw2 (cntW g.lw) ≤ offT g o; omega)
      · intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact apart_le (by show offA g o + lw2 (cntW g.aw) ≤ offC g o; omega)
        · exact hr4 _ (by show offA g o + lw2 (cntW g.aw) ≤ offT g o; omega)
      · intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl
        exact hr4 _ (by show offC g o + lw2 (cntW g.cw) ≤ offT g o; omega)
  ·
    unfold TailsApart tailRuns
    exact ⟨trivial, List.pairwise_singleton _ _⟩
  ·
    rw [hc] at hDG hG
    have hlw' : listWords cv.lps.length = lw2 (cntW g.lw) := by rw [hc] at hlw; exact hlw
    obtain ⟨_, hV, _, _, _, _, _, _, hn, _, _⟩ := hDG
    have hk := kindB_rec hV
    have hk4 : ¬ kindB x = 4 := by omega
    rw [ite_eq_right hk4, ite_eq_left hk] at h4
    have hnr : nRul x = rules.length := by unfold nRul; rw [← hn, fld_lo32]
    have hszv : szOf x ar g = 6 + lw2 (cntW g.lw) + (2 * nRul x + (if hasFire x then
        (nLev g + 3) / 2 + (if fireKind g = 1 then lw2 (nPin g) else 0) else 0)) := by
      unfold szOf; rw [ite_eq_right hk4, ite_eq_left hk]
    have hRle : offA g o + 2 * nRul x ≤ o + szOf x ar g := by
      have : 0 ≤ (if hasFire x then (nLev g + 3) / 2 + (if fireKind g = 1 then lw2 (nPin g) else 0) else 0) :=
        Nat.zero_le _
      omega
    have hnr_lt : nRul x < 2 ^ 32 := by unfold nRul; exact Nat.mod_lt _ (by decide)
    have hp4a : fld (ws'.getD (o + 4) 0) 32 32 = offA g o := by rw [h4, fld_pack_hi hnr_lt (by omega)]
    have hp4n : fld (ws'.getD (o + 4) 0) 0 32 = nRul x := by rw [h4, fld_pack_lo hnr_lt (by omega)]
    have hfb : (fireExtent ws' o).1 = offA g o + 2 * nRul x := by
      show fireBase ws' o = _
      unfold fireBase rulesExtent
      rw [hp4a, hp4n]
    obtain ⟨hf1, hf2⟩ := hfire cv mI rP isK rules hc
    refine ⟨⟨inTile_of (by rw [hp4a]; omega) (by rw [hp4a, hcs, ← hnr]; omega), hf1, hf2,
      fun _ => by rw [hp4a, hcs]; omega⟩, ?_⟩
    simp only [TailsApart, tailRuns, listRun, hp1, hp4a, hlw']
    have hr3 : ∀ a : TRun, a.p + a.n ≤ offA g o + 2 * nRul x → RunsApart a
        (if FireWalked ws' o then ⟨(fireExtent ws' o).1, (fireExtent ws' o).2, true⟩ else ⟨0, 0, false⟩) := by
      intro a ha
      by_cases hwk : FireWalked ws' o
      · rw [ite_eq_left hwk]; exact apart_le (by rw [hfb]; exact ha)
      · rw [ite_eq_right hwk]; exact apart_n0 rfl
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_
      (List.Pairwise.cons (fun _ h => absurd h List.not_mem_nil) List.Pairwise.nil))
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact apart_le (by show o + 6 + lw2 (cntW g.lw) ≤ offA g o; omega)
      · exact hr3 _ (by show o + 6 + lw2 (cntW g.lw) ≤ offA g o + 2 * nRul x; omega)
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl
      exact hr3 _ (by show offA g o + 2 * rules.length ≤ offA g o + 2 * nRul x; omega)

open CrecDecode in
/-- **The made CREC is no theorem** (`EnvRep.thm0` is vacuous for it): its kind byte is 4, 5 or 6, the kinds the
descriptor's facts allow (`DescAtG`), read off `made_of_spec'`'s `CRecOK`. -/
theorem crec_kind_ne3 (x : CmE) (ar : Bool) (g : CmG) (hD : DescAtA ar x.b x.R x.W x.dw x.tb x.fv x.c) (hG : GOK x g)
    (ws : List (BitVec 64)) (o : Nat) (hroom : o + szOf x ar g ≤ ws.length) (hcap : ws.length < 2 ^ 32) :
    kindOf (crecImg x ar g ws o) o ≠ 3 := by
  have hK := (made_of_spec' x ar g hD hG ws o hroom hcap).2.2.2.2.2.1.2.2.2.2
  have hDG := descA_G hD
  unfold kindOf
  rcases hc : x.c with cv | cv | cv | ⟨cv, caps⟩ | ⟨cv, nP, nF, T⟩ | ⟨cv, mI, rP, isK, rules⟩
  · rw [hc] at hDG; exact hDG.elim
  · rw [hc] at hDG; exact hDG.elim
  · rw [hc] at hDG; exact hDG.elim
  · rw [hc] at hK; rw [hK.1]; decide
  · rw [hc] at hK; rw [hK.1]; decide
  · rw [hc] at hK; rw [hK.1]; decide

theorem crec_laid (x : CmE) (ar : Bool) (g : CmG) (hD : DescAtA ar x.b x.R x.W x.dw x.tb x.fv x.c) (hG : GOK x g)
    (ws : List (BitVec 64)) (o : Nat) (hroom : o + szOf x ar g ≤ ws.length) (hcap : ws.length < 2 ^ 32) :
    ConLecheX86.Prove.Env.Laid.LaidOut (crecImg x ar g ws o) o x.c :=
  ⟨crec_tailsIn x ar g hD hG ws o hroom hcap (crec_ktails_fire x ar g hD hG ws o hroom hcap),
    crec_fireAt x ar g hD hG ws o hroom hcap,
    fun h6 hw => Or.inr (crec_fireNamed_core x ar g hD hG ws o hroom hcap h6 hw)⟩

open CrecDecode in
theorem made_of_spec_laid (x : CmE) (ar : Bool) (g : CmG) (hD : DescAtA ar x.b x.R x.W x.dw x.tb x.fv x.c)
    (hG : GOK x g) (ws : List (BitVec 64)) (o : Nat) (hroom : o + szOf x ar g ≤ ws.length)
    (hcap : ws.length < 2 ^ 32) :
    CrecMadeWL ws (crecImg x ar g ws o) o (szOf x ar g) x.c x.tb x.fv :=
  CrecMadeWL.of (made_of_spec' x ar g hD hG ws o hroom hcap)
    ⟨crec_laid x ar g hD hG ws o hroom hcap, crec_kind_ne3 x ar g hD hG ws o hroom hcap,
      crec_fireAt_fv x ar g hD hG ws o hroom hcap⟩

end ConLecheX86.Prove.F11.Blk
