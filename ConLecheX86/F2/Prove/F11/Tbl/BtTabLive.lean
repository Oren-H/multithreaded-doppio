-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.M1.LinkBase
import ConLecheX86.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.Leaf (LiveNm)

namespace ConLecheX86.F2.Prove.F11.Tbl.TabLiveB
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Tbl

/-- A name that decodes is a NAME node. -/
theorem isNameN_of_decodeN {st : Store} {h : Handle} (hd : (st.decodeN h).isSome = true) : IsNameN st h := by
  rw [Store.decodeN] at hd
  cases hn : st.node? h with
  | none => simp [Store.viewN?, hn] at hd
  | some nd =>
    cases nd with
    | n v => exact ⟨v, hn⟩
    | _ => simp [Store.viewN?, hn] at hd

theorem mem_projMembersFrom {p : BlockShape} :
    ∀ {i : Nat} {l : List MemberShape} {ms : MemberShape}, ms ∈ projMembersFrom p i l → ms ∈ l
  | _, [], _, h => by simp [projMembersFrom] at h
  | i, m :: rest, ms, h => by
    unfold projMembersFrom at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_projMembersFrom h)
    · exact List.mem_cons_of_mem _ (mem_projMembersFrom h)

theorem mem_ctors_of_structCtor {ms : MemberShape} {c : CValH × Nat} (h : ms.structCtor? = some c) :
    c ∈ ms.ctors := by
  unfold MemberShape.structCtor? at h
  split at h
  · rename_i c' hc
    by_cases h0 : ms.nIdx = 0
    · simp [h0] at h
      subst h
      simp [hc]
    · simp [h0] at h
  · simp at h

/-- **The model's tables come from the members' structure constructors.** -/
theorem blockTables_ctor {σ : Type} [IndCtx σ] (p : BlockShape) :
    ∀ (l : List MemberShape) (s s' : σ) (ts : List ProjTableH),
      blockTablesF2 p l s = .ok (some ts, s') →
        ∀ t ∈ ts, ∃ ms ∈ l, ∃ c, ms.structCtor? = some c ∧ t.ctor = c.1.name
  | [], s, s', ts, h => by
    have h' : (pure (some []) : AM σ (Option (List ProjTableH))) s = .ok (some ts, s') := h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h'
    intro t ht
    rw [← h'.1] at ht
    simp at ht
  | ms :: rest, s, s', ts, h => by
    cases hc : ms.structCtor? with
    | none =>
      have h' : blockTablesF2 p rest s = .ok (some ts, s') := by
        have e : blockTablesF2 p (ms :: rest) = (blockTablesF2 p rest : AM σ _) := by simp only [blockTablesF2.eq_2, hc]
        rw [e] at h; exact h
      intro t ht
      obtain ⟨m, hm, c, hmc, htc⟩ := blockTables_ctor p rest s s' ts h' t ht
      exact ⟨m, List.mem_cons_of_mem _ hm, c, hmc, htc⟩
    | some c =>
      have e : blockTablesF2 p (ms :: rest) = (do
          match ← structProjBodiesF2 ms.declared.name p.nP c.2 c.1.type with
          | some bodies =>
            let t : ProjTableH := ⟨ms.declared.name, p.lps, p.nP, c.1.name, c.2, bodies⟩
            pure ((← blockTablesF2 p rest).map (t :: ·))
          | none => pure none : AM σ _) := by
        simp only [blockTablesF2.eq_2, hc]; rfl
      rw [e] at h
      simp only [bind, StateT.bind] at h
      cases hs : structProjBodiesF2 ms.declared.name p.nP c.2 c.1.type s with
      | error x => rw [hs] at h; cases h
      | ok r =>
        obtain ⟨ob, s1⟩ := r
        rw [hs] at h
        cases ob with
        | none =>
          simp only [pure] at h
          cases h
        | some bodies =>
          simp only [Except.bind] at h
          simp only [StateT.bind] at h
          cases hr : blockTablesF2 p rest s1 with
          | error x => rw [hr] at h; simp [bind, Except.bind] at h
          | ok r2 =>
            obtain ⟨ots, s2⟩ := r2
            rw [hr] at h
            simp only [bind, Except.bind, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨h1, _⟩ := h
            cases ots with
            | none => simp at h1
            | some ts2 =>
              simp only [Option.map_some, Option.some.injEq] at h1
              intro t ht
              rw [← h1] at ht
              rcases List.mem_cons.mp ht with rfl | ht
              · exact ⟨ms, List.mem_cons_self, c, hc, rfl⟩
              · obtain ⟨m, hm, c', hmc, htc⟩ := blockTables_ctor p rest s1 s2 ts2 hr t ht
                exact ⟨m, List.mem_cons_of_mem _ hm, c', hmc, htc⟩

/-- **The tables `ib_block_tables` answers are `TabLive` in the store after the call**, from the pure facts of
`blockTablesC`'s post (model run, `btSig.res`, store extension), `ShA.regs`' `ShapeLive` in the store before, and
the store after being well formed. -/
theorem tabLive_of_bt (I : IndCtx RState) {p : BlockShape} {σ σ' : RState} {ts : List ProjTableH}
    (hm : @blockTablesF2 RState I p p.projMembers σ = .ok (some ts, σ'))
    (hlive : G2.ShapeLive σ.store p) (hx : σ.store.Ext σ'.store) (hwf : σ'.store.WF)
    (hb : ∀ t ∈ ts, ∀ b ∈ t.bodies.toList, LiveE σ'.store b) :
    ∀ tb ∈ ts, Blk.TabLive σ'.store tb := by
  intro tb htb
  refine ⟨?_, fun b hbm => ?_⟩
  · obtain ⟨ms, hms, c, hmc, htc⟩ := blockTables_ctor p p.projMembers σ σ' ts hm tb htb
    have hms' : ms ∈ p.members := mem_projMembersFrom hms
    have hcv : G2.CVLiveN σ.store c.1 := (hlive.1 ms hms').2.2 c (mem_ctors_of_structCtor hmc)
    have hnm : LiveNm σ.store c.1.name := hcv.2.1
    rw [htc]
    exact isNameN_of_decodeN (isSome_decodeN_of_ext hx hnm)
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hb tb htb b hbm)
    exact ConLecheX86.Link.decodeE_isSome_of_view hwf hv

/-- A table's own facts survive the store's growth. -/
theorem tabLive_ext {st st' : Store} (hx : st.Ext st') {tb : ProjTableH} (h : Blk.TabLive st tb) :
    Blk.TabLive st' tb := by
  obtain ⟨⟨v, hv⟩, hb⟩ := h
  refine ⟨⟨v, hx.node? hv⟩, fun b hbm => ?_⟩
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (hb b hbm)
  rw [ConLecheX86.Link.decodeE_ext hx he]
  rfl

/-- **`ib_block_tables`' answer, as `ib_check_block` reads it** (the post of `blockTablesC` / `Drv.tablesIC`: the
model run, the store's growth, its well-formedness, and the `res` conjunct "every body of `some ts` is live"):
every table is `TabLive` in the call's return store and in every store that grows from it. -/
theorem tabLive_of_btRes (I : IndCtx RState) {p : BlockShape} {σ σ' : RState} {v : Option (List ProjTableH)}
    {ts : List ProjTableH} {st : Store}
    (hm : @blockTablesF2 RState I p p.projMembers σ = .ok (v, σ')) (hv : v = some ts)
    (hlive : G2.ShapeLive σ.store p) (hx : σ.store.Ext σ'.store) (hwf : σ'.store.WF)
    (hres : ∀ ts', v = some ts' → ∀ t ∈ ts', ∀ e ∈ t.bodies.toList, LiveE σ'.store e)
    (hx2 : σ'.store.Ext st) :
    ∀ tb ∈ ts, Blk.TabLive st tb := by
  subst hv
  exact fun tb htb => tabLive_ext hx2 (tabLive_of_bt I hm hlive hx hwf (hres ts rfl) tb htb)

end ConLecheX86.F2.Prove.F11.Tbl.TabLiveB
