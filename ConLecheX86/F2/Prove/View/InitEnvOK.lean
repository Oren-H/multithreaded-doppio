import ConLecheX86.F2.Prove.View.InitWhole
import ConLecheX86.Prove.View.InitEnvOK
import ConLecheX86.F2.Prove.F7.EnvKView

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.F7
open ConLecheX86.Link (natOpNamesH_iff natDivModNamesH_iff byteOpNamesH_iff ofListGateNamesH_iff wkN_natOpNames_name
  wkN_natDivModNames_name wkN_byteOpNames_name wkN_ofListGateNames_name nameIs_iff)

namespace ConLecheX86.F2.Prove.View.InitEnv

open ConLecheX86.Prove.View.InitEnv (findV_empty findTableV_empty flagOf_prop natOp_flag natOp_name natDivMod_flag
  natDivMod_name byteOp_flag byteOp_name ofListGate_flag ofListGate_name byteSize_flag byteSize_name byteGet_flag
  byteGet_name contains_one flagNumW_flagWord natBinOpOfH?_name flagOf_op fld_flagWord)

private theorem ie_node_of_decodeN {st : Store} {h : Handle} {N : Name} (hd : st.decodeN h = some N) :
    ∃ v, st.node? h = some (.n v) := by
  cases hv : st.viewN? h with
  | none =>
    have h0 : st.decodeN h = none := by rw [Store.decodeN.eq_def, hv]
    rw [h0] at hd
    cases hd
  | some w =>
    refine ⟨w, ?_⟩
    unfold Store.viewN? at hv
    split at hv
    · rename_i v hn
      cases hv
      exact hn
    · cases hv

theorem NameFlagsOK.of_flagWords {st : Store} {wk : Wk} {us : List (BitVec 32)} (hwf : st.WF) (hwk : WkOK st wk)
    (hf : ∀ h n, st.decodeN h = some n →
      u64At us (h + 4) = BitVec.ofNat 64 ((ConLecheX86.Link.flagOf n).toNat * 2 ^ 32)) :
    ConLecheX86.F2.Prove.F7.NameFlagsOK st wk us := by
  intro c v hn
  obtain ⟨N, hN⟩ := Option.isSome_iff_exists.mp (decodeN_of_node hwf hn)
  unfold NFlagW
  rw [hf c N hN, flagNumW_flagWord _ (ConLecheX86.Link.flagOf N).toNat_lt]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [natOpNamesH_iff hwf hwk hN, ← wkN_natOpNames_name]
    exact (flagOf_prop (fun f => 8 ≤ f % 32 ∧ f % 32 < 15) WkN.natOpNames natOp_flag natOp_name (fun h => by simp at h) N).symm
  · rw [natDivModNamesH_iff hwf hwk hN, ← wkN_natDivModNames_name]
    exact (flagOf_prop (fun f => 15 ≤ f % 32 ∧ f % 32 < 23) WkN.natDivModNames natDivMod_flag natDivMod_name (fun h => by simp at h) N).symm
  · rw [byteOpNamesH_iff hwf hwk hN, ← wkN_byteOpNames_name]
    exact (flagOf_prop (fun f => 23 ≤ f % 32 ∧ f % 32 < 26) WkN.byteOpNames byteOp_flag byteOp_name (fun h => by simp at h) N).symm
  · rw [ofListGateNamesH_iff hwf hwk hN, ← wkN_ofListGateNames_name]
    exact (flagOf_prop (fun f => 26 ≤ f % 32) WkN.ofListGateNames ofListGate_flag ofListGate_name (fun h => by simp at h) N).symm
  · rw [nameIs_iff hwf hwk hN, ← contains_one]
    exact (flagOf_prop (fun f => f % 32 = 23) [.byteArraySizeName] byteSize_flag byteSize_name (fun h => by simp at h) N).symm
  · rw [nameIs_iff hwf hwk hN, ← contains_one]
    exact (flagOf_prop (fun f => f % 32 = 24) [.byteArrayGetAsNatName] byteGet_flag byteGet_name (fun h => by simp at h) N).symm

/-- **EXACT OPERATION FLAGS from the front's name words**. -/
theorem NameFlagsX.of_flagWords {st : Store} {fe : EnvV} {us : List (BitVec 32)} (hwf : st.WF)
    (hwk : WkOK st fe.wk)
    (hf : ∀ h n, st.decodeN h = some n →
      u64At us (h + 4) = BitVec.ofNat 64 ((ConLecheX86.Link.flagOf n).toNat * 2 ^ 32)) :
    ConLecheX86.F2.Prove.F7.NameFlagsX st fe us := by
  intro c v hn op
  obtain ⟨N, hN⟩ := Option.isSome_iff_exists.mp (decodeN_of_node hwf hn)
  have hw : u64At us (c + 4) = BitVec.ofNat 64 ((ConLecheX86.Link.flagOf N).toNat * 2 ^ 32) := hf c N hN
  rw [natBinOpOfH?_name hwf hwk hN, flagOf_op N op, hw]
  have hlt : (ConLecheX86.Link.flagOf N).toNat < 256 := (ConLecheX86.Link.flagOf N).toNat_lt
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  constructor <;> intro h <;> omega

theorem envOKWEntry : ConLecheX86.F2.Prove.View.EnvOKWEntry := by
  intro wk st img e hok hwk hdecl hf he
  have hwf : st.WF := hok.wf2.toWF
  have hname0 : ∀ h (v : NodeN), st.node? h = some (.n v) → ConLecheX86.F2.Prove.Env.nw img.us h = 0 := by
    intro h v hn
    obtain ⟨N, hN⟩ := Option.isSome_iff_exists.mp (decodeN_of_node hwf hn)
    have hw : u64At img.us (h + 4) = BitVec.ofNat 64 ((ConLecheX86.Link.flagOf N).toNat * 2 ^ 32) := hf h N hN
    unfold ConLecheX86.F2.Prove.Env.nw
    rw [hw]
    exact fld_flagWord _ (ConLecheX86.Link.flagOf N).toNat_lt
  have hempty : ∀ (k : Nat) (c : CInfoH), (EnvV.ofT EnvT.empty wk).base.consts[k]? = some c → False := by
    intro k c hk
    simp [EnvV.ofT, EnvT.empty] at hk
  have hoff : ∀ (k o : Nat), e.off[k]? = some o → False := by
    intro k o hk
    rw [he.off0] at hk
    simp at hk
  refine
    { rep := ?_
      names := fun n c hf' => by rw [findV_empty] at hf'; cases hf'
      types := fun n c hf' => by rw [findV_empty] at hf'; cases hf'
      tctors := fun T tb hf' => by rw [findTableV_empty] at hf'; cases hf'
      lives := fun n c hf' => by rw [findV_empty] at hf'; cases hf'
      tbodies := fun T tb hf' => by rw [findTableV_empty] at hf'; cases hf'
      decs := fun n c hf' => by rw [findV_empty] at hf'; cases hf'
      flags := NameFlagsOK.of_flagWords hwf hwk hf
      wkN := fun k => ie_node_of_decodeN (hwk k)
      envDec := by simp [EnvDec, EnvV.ofT, EnvT.empty, EnvT.decode]
      decls := ?_
      flagsX := NameFlagsX.of_flagWords hwf hwk hf
      ovlDec := ConLecheX86.Prove.F7.OvlDec.ofT }
  · refine
      { et_pos := by simp [he.et1]
        et_le := by rw [he.et1]; exact he.et_le
        ews_cap := he.ews_cap
        rt_le := by rw [he.rt0]; exact Nat.zero_le _
        eb_geom := he.eb_geom
        rb_geom := he.rb_geom
        ob_geom := he.ob_geom
        rb_eb := he.rb_eb
        ows_len := he.ows_len
        mws_len := by rw [he.mws0, List.length_replicate]
        rws_len := he.rws_len
        off_len := by simp [he.off0, EnvV.ofT, EnvT.empty]
        off_pos := fun k o hk => (hoff k o hk).elim
        off_mono := by rw [he.off0]; exact List.Pairwise.nil
        crec := fun k c o hk _ => (hempty k c hk).elim
        word := fun h v hn => ⟨iff_of_true (hdecl h) (hname0 h v hn), fun k hk => by rw [hdecl h] at hk; cases hk⟩
        decl_name := fun h hh => (hh (hdecl h)).elim
        own_decl := fun k c hk => (hempty k c hk).elim
        name := fun _ _ k c _ _ hk => (hempty k c hk).elim
        tile := fun k o hk => (hoff k o hk).elim
        own := fun k c o hk _ => (hempty k c hk).elim
        tables := by simp [EnvV.ofT, EnvT.empty]
        tables_in := fun k c o hk _ _ _ => (hempty k c hk).elim
        n_le := by rw [he.n0]; exact Nat.zero_le _
        ovl_len := by simp [EnvV.ofT, he.n0]
        ovl := fun j c hj => by simp [EnvV.ofT] at hj
        map := by rw [he.n0, he.mws0, mapAt]
        probe := fun j hj => by rw [he.n0] at hj; omega
        fresh := fun j hj => by rw [he.n0] at hj; omega
        laid := fun k c o hk _ => (hempty k c hk).elim
        w0 := he.w0
        thm0 := fun k o hk _ => (hoff k o hk).elim }
  · intro g hg
    obtain ⟨N, hN⟩ := Option.isSome_iff_exists.mp hg
    rw [hf g N hN, BitVec.toNat_ofNat]
    have hlt : (ConLecheX86.Link.flagOf N).toNat < 256 := (ConLecheX86.Link.flagOf N).toNat_lt
    exact iff_of_true (by omega) (hdecl g)

end ConLecheX86.F2.Prove.View.InitEnv

namespace ConLecheX86.F2.Prove.View

theorem envOKWEntry : EnvOKWEntry := InitEnv.envOKWEntry

end ConLecheX86.F2.Prove.View
