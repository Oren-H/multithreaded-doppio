import ConLecheX86.F2.Prove.F5c.LPModelT

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F5c (LvOK lvOK_ext)

namespace ConLecheX86.F2.Prove.F5c

/-- A probe's hit decodes when the table's results do. -/
theorem hit_dec {s : ILPS} {h r : Handle} (ht : LPTabDec s.st s.tab) (hh : s.hit h = some r) :
    (s.st.decodeE r).isSome := by
  unfold ILPS.hit at hh
  split at hh
  · rename_i k r1 heq
    split at hh
    · cases hh; exact ht _ _ _ heq
    · cases hh
  · cases hh

/-- The arm's end, inverted: an answer of `ilpOut h` is the arm's answer with the slot of `h` written. -/
theorem ilpOut_inv {h r : Handle} {o : Option (Handle × ILPS)} {s' : ILPS} (he : ilpOut h o = some (r, s')) :
    ∃ s2, o = some (r, s2) ∧ s' = s2.put h r := by
  cases o with
  | none => cases he
  | some p =>
    obtain ⟨r2, s2⟩ := p
    simp only [ilpOut, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨s2, rfl, rfl⟩

/-- The slot write keeps the table's results decoding when the written result decodes. -/
theorem LPTabDec.putS {s : ILPS} {h r : Handle} (ht : LPTabDec s.st s.tab) (hr : (s.st.decodeE r).isSome) :
    LPTabDec (s.put h r).st (s.put h r).tab := by
  intro i k r' hti
  simp only [ILPS.put] at hti
  split at hti
  · simp only [Option.some.injEq, Prod.mk.injEq] at hti
    rw [← hti.2]; exact hr
  · exact ht i k r' hti

/-- The arm's intern and slot write, after the children: what the walk leaves. -/
theorem lp_fin {s s2 s3 : ILPS} {v : NodeE} {r h : Handle} (hx : Ext s.st s2.st) (hwf : s2.st.WF2)
    (ht : LPTabDec s2.st s2.tab) (hi : s2.internF2 v = some (r, s3)) (hk : s2.st.KidsOK (.e v)) :
    (s3.put h r).st.WF2 ∧ Ext s.st (s3.put h r).st ∧ ((s3.put h r).st.decodeE r).isSome ∧
      LPTabDec (s3.put h r).st (s3.put h r).tab := by
  obtain ⟨hi', htab⟩ := internF2_inv hi
  obtain ⟨w, x, hn, -⟩ := ConLecheX86.Link.intern2_spec_WF2 (v := .e v) hwf hk hi'
  have hd : (s3.st.decodeE r).isSome := decodeE_isSome_view w.toWF (viewE_of_nodeE hn)
  have ht3 : LPTabDec s3.st s3.tab := by rw [htab]; exact ht.ext x
  exact ⟨w, hx.trans x, hd, LPTabDec.putS ht3 hd⟩

variable {ks us : List Handle}

/-- **The walk keeps `WF2`, grows the store, its answer decodes, the table's results decode**. -/
theorem instLPGoTF2_grows : ∀ (h : Handle) (s : ILPS) (r : Handle) (s' : ILPS),
    s.st.WF2 → LvOK ks us s.st = true → (s.st.decodeE h).isSome → LPTabDec s.st s.tab →
    instLPGoTF2 ks us h s = some (r, s') →
    s'.st.WF2 ∧ Ext s.st s'.st ∧ (s'.st.decodeE r).isSome ∧ LPTabDec s'.st s'.tab := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  have henter : ∀ x, x < h → ∀ (s : ILPS) (r : Handle) (s' : ILPS),
      s.st.WF2 → LvOK ks us s.st = true → (s.st.decodeE x).isSome → LPTabDec s.st s.tab →
      instLPEnterTF2 ks us x s = some (r, s') →
      s'.st.WF2 ∧ Ext s.st s'.st ∧ (s'.st.decodeE r).isSome ∧ LPTabDec s'.st s'.tab := by
    intro x hx s r s' hwf hl hd ht hrun
    rw [instLPEnterTF2.eq_def] at hrun
    split at hrun
    · cases hrun; exact ⟨hwf, Ext.refl _, hd, ht⟩
    · exact ih x hx s r s' hwf hl hd ht hrun
  intro s r s' hwf hl hd ht hrun
  rw [instLPGoTF2.eq_def] at hrun
  split at hrun
  · rename_i r0 hh
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨hwf, Ext.refl _, hit_dec ht hh, ht⟩
  · obtain ⟨v, hv⟩ := view_of_isSome hd
    rw [hv] at hrun
    cases v with
    | bvar _ => cases hrun; exact ⟨hwf, Ext.refl _, hd, ht⟩
    | natLit _ => cases hrun; exact ⟨hwf, Ext.refl _, hd, ht⟩
    | strLit _ => cases hrun; exact ⟨hwf, Ext.refl _, hd, ht⟩
    | sort u =>
      have ku := ConLecheX86.Prove.F5c.lp_kids_sort hwf.toWF hv
      simp only at hrun
      obtain ⟨s2, ho, rfl⟩ := ilpOut_inv hrun
      split at ho
      · cases ho
      · rename_i u' st₁ h1
        obtain ⟨w1, x1, d1⟩ := substLW_grows u s.st u' st₁ hwf hl ku h1
        exact lp_fin (s2 := { st := st₁, tab := s.tab }) x1 w1 (ht.ext x1) ho d1
    | const n vs =>
      obtain ⟨kn, kvs⟩ := ConLecheX86.Prove.F5c.lp_kids_const hwf.toWF hv
      simp only at hrun
      obtain ⟨s2, ho, rfl⟩ := ilpOut_inv hrun
      split at ho
      · cases ho
      · rename_i vs' st₁ h1
        obtain ⟨w1, x1, d1⟩ := substLsNodeW_grows hwf hl kvs h1
        exact lp_fin (s2 := { st := st₁, tab := s.tab }) x1 w1 (ht.ext x1) ho ⟨isSomeN_ext x1 kn, d1⟩
    | fvar idx ty =>
      have kt := ConLecheX86.Prove.F5c.lp_kids_fvar hwf.toWF hv
      simp only at hrun
      split at hrun
      · rename_i hty
        obtain ⟨s2, ho, rfl⟩ := ilpOut_inv hrun
        cases h1 : instLPEnterTF2 ks us ty s with
        | none => rw [h1] at ho; cases ho
        | some p1 =>
          obtain ⟨ty', s1⟩ := p1
          rw [h1] at ho
          simp only at ho
          split at ho
          case isFalse => cases ho
          rename_i hix
          obtain ⟨w1, x1, d1, t1⟩ := henter ty hty s ty' s1 hwf hl kt ht h1
          exact lp_fin x1 w1 t1 ho d1
      · cases hrun
    | app f a =>
      obtain ⟨kf, ka⟩ := kids_app hwf.toWF hv
      simp only at hrun
      split at hrun
      · rename_i hf
        split at hrun
        · rename_i ha
          obtain ⟨s3, ho, rfl⟩ := ilpOut_inv hrun
          cases h1 : instLPEnterTF2 ks us f s with
          | none => rw [h1] at ho; cases ho
          | some p1 =>
            obtain ⟨f', s1⟩ := p1
            rw [h1] at ho
            simp only at ho
            obtain ⟨w1, x1, d1, t1⟩ := henter f hf s f' s1 hwf hl kf ht h1
            cases h2 : instLPEnterTF2 ks us a s1 with
            | none => rw [h2] at ho; cases ho
            | some p2 =>
              obtain ⟨a', s2⟩ := p2
              rw [h2] at ho
              simp only at ho
              obtain ⟨w2, x2, d2, t2⟩ := henter a ha s1 a' s2 w1 (lvOK_ext x1 hl) (isSome_ext x1 ka) t1 h2
              exact lp_fin (x1.trans x2) w2 t2 ho ⟨isSome_ext x2 d1, d2⟩
        · cases hrun
      · cases hrun
    | lam t b =>
      obtain ⟨kt, kb⟩ := kids_lam hwf.toWF hv
      simp only at hrun
      split at hrun
      · rename_i htt
        split at hrun
        · rename_i hb
          obtain ⟨s3, ho, rfl⟩ := ilpOut_inv hrun
          cases h1 : instLPEnterTF2 ks us t s with
          | none => rw [h1] at ho; cases ho
          | some p1 =>
            obtain ⟨t', s1⟩ := p1
            rw [h1] at ho
            simp only at ho
            obtain ⟨w1, x1, d1, t1⟩ := henter t htt s t' s1 hwf hl kt ht h1
            cases h2 : instLPEnterTF2 ks us b s1 with
            | none => rw [h2] at ho; cases ho
            | some p2 =>
              obtain ⟨b', s2⟩ := p2
              rw [h2] at ho
              simp only at ho
              obtain ⟨w2, x2, d2, t2⟩ := henter b hb s1 b' s2 w1 (lvOK_ext x1 hl) (isSome_ext x1 kb) t1 h2
              exact lp_fin (x1.trans x2) w2 t2 ho ⟨isSome_ext x2 d1, d2⟩
        · cases hrun
      · cases hrun
    | forallE t b =>
      obtain ⟨kt, kb⟩ := kids_forallE hwf.toWF hv
      simp only at hrun
      split at hrun
      · rename_i htt
        split at hrun
        · rename_i hb
          obtain ⟨s3, ho, rfl⟩ := ilpOut_inv hrun
          cases h1 : instLPEnterTF2 ks us t s with
          | none => rw [h1] at ho; cases ho
          | some p1 =>
            obtain ⟨t', s1⟩ := p1
            rw [h1] at ho
            simp only at ho
            obtain ⟨w1, x1, d1, t1⟩ := henter t htt s t' s1 hwf hl kt ht h1
            cases h2 : instLPEnterTF2 ks us b s1 with
            | none => rw [h2] at ho; cases ho
            | some p2 =>
              obtain ⟨b', s2⟩ := p2
              rw [h2] at ho
              simp only at ho
              obtain ⟨w2, x2, d2, t2⟩ := henter b hb s1 b' s2 w1 (lvOK_ext x1 hl) (isSome_ext x1 kb) t1 h2
              exact lp_fin (x1.trans x2) w2 t2 ho ⟨isSome_ext x2 d1, d2⟩
        · cases hrun
      · cases hrun
    | letE t x b =>
      obtain ⟨kt, kx, kb⟩ := kids_letE hwf.toWF hv
      simp only at hrun
      split at hrun
      · rename_i htt
        split at hrun
        · rename_i hx
          split at hrun
          · rename_i hb
            obtain ⟨s4, ho, rfl⟩ := ilpOut_inv hrun
            cases h1 : instLPEnterTF2 ks us t s with
            | none => rw [h1] at ho; cases ho
            | some p1 =>
              obtain ⟨t', s1⟩ := p1
              rw [h1] at ho
              simp only at ho
              obtain ⟨w1, x1, d1, t1⟩ := henter t htt s t' s1 hwf hl kt ht h1
              cases h2 : instLPEnterTF2 ks us x s1 with
              | none => rw [h2] at ho; cases ho
              | some p2 =>
                obtain ⟨x', s2⟩ := p2
                rw [h2] at ho
                simp only at ho
                obtain ⟨w2, x2, d2, t2⟩ := henter x hx s1 x' s2 w1 (lvOK_ext x1 hl) (isSome_ext x1 kx) t1 h2
                cases h3 : instLPEnterTF2 ks us b s2 with
                | none => rw [h3] at ho; cases ho
                | some p3 =>
                  obtain ⟨b', s3⟩ := p3
                  rw [h3] at ho
                  simp only at ho
                  obtain ⟨w3, x3, d3, t3⟩ := henter b hb s2 b' s3 w2 (lvOK_ext (x1.trans x2) hl)
                    (isSome_ext (x1.trans x2) kb) t2 h3
                  exact lp_fin ((x1.trans x2).trans x3) w3 t3 ho
                    ⟨isSome_ext (x2.trans x3) d1, isSome_ext x3 d2, d3⟩
          · cases hrun
        · cases hrun
      · cases hrun
    | proj sn i e =>
      obtain ⟨kn, ke⟩ := kids_proj hwf.toWF hv
      simp only at hrun
      split at hrun
      · rename_i he
        obtain ⟨s2, ho, rfl⟩ := ilpOut_inv hrun
        cases h1 : instLPEnterTF2 ks us e s with
        | none => rw [h1] at ho; cases ho
        | some p1 =>
          obtain ⟨e', s1⟩ := p1
          rw [h1] at ho
          simp only at ho
          obtain ⟨w1, x1, d1, t1⟩ := henter e he s e' s1 hwf hl ke ht h1
          exact lp_fin x1 w1 t1 ho ⟨isSomeN_ext x1 kn, d1⟩
      · cases hrun

/-- The same through the cutoff. -/
theorem instLPEnterTF2_grows {x : Handle} {s : ILPS} {r : Handle} {s' : ILPS}
    (hwf : s.st.WF2) (hl : LvOK ks us s.st = true) (hd : (s.st.decodeE x).isSome) (ht : LPTabDec s.st s.tab)
    (hrun : instLPEnterTF2 ks us x s = some (r, s')) :
    s'.st.WF2 ∧ Ext s.st s'.st ∧ (s'.st.decodeE r).isSome ∧ LPTabDec s'.st s'.tab := by
  rw [instLPEnterTF2.eq_def] at hrun
  split at hrun
  · cases hrun; exact ⟨hwf, Ext.refl _, hd, ht⟩
  · exact instLPGoTF2_grows x s r s' hwf hl hd ht hrun

/-- **The top**: `instLPWTF2` keeps `WF2`, grows the store, its answer decodes. -/
theorem instLPWTF2_grows {p : MemoPolicy} {st st' : Store} {e r : Handle} (hwf : st.WF2)
    (hl : LvOK ks us st = true) (hd : (st.decodeE e).isSome) (hrun : instLPWTF2 p st ks us e = some (r, st')) :
    st'.WF2 ∧ Ext st st' ∧ (st'.decodeE r).isSome := by
  unfold instLPWTF2 at hrun
  split at hrun
  · cases hrun; exact ⟨hwf, Ext.refl _, hd⟩
  · split at hrun
    · cases hrun; exact ⟨hwf, Ext.refl _, hd⟩
    · split at hrun
      · rename_i r1 w hgo
        simp only [Option.some.injEq, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        obtain ⟨w1, x1, d1, -⟩ := instLPGoTF2_grows e { st := st } r1 w hwf hl hd (LPTabDec.empty st) hgo
        exact ⟨w1, x1, d1⟩
      · cases hrun

end ConLecheX86.F2.Prove.F5c
