import ConLecheX86.F2.Prove.F11.DabsModel

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Link
open ConLecheX86.Prove.Walk

namespace ConLecheX86.F2.Prove.F11.TargetAbs
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.TargetAbs

variable {names : List Handle} {lvls : Handle} {holes : List Handle}

structure AbsLeft (names : List Handle) (lvls : Handle) (holes : List Handle) (e : Handle) (st stp : Store) : Prop where
  wf : stp.WF
  ext : Ext st stp
  run : taw names lvls holes e stp = taw names lvls holes e st

theorem AbsLeft.refl {e : Handle} {st : Store} (h : st.WF) : AbsLeft names lvls holes e st st := ⟨h, Ext.refl _, rfl⟩

theorem taw_found {c r : Handle} {st st1 stp : Store} (hwf : st.WF) (hl : HolesLive holes st) (h : taw names lvls holes c st = some (r, st1)) (hwt : stp.WF) (hx : Ext st1 stp) :
    taw names lvls holes c stp = some (r, stp) := taw_rewalk names lvls holes c st r st1 hwf hl (taw_start hwf h) h stp hx hwt

theorem taw_ext {c r : Handle} {st st1 : Store} (hwf : st.WF) (hl : HolesLive holes st) (h : taw names lvls holes c st = some (r, st1)) : Ext st st1 :=
  (taw_grows names lvls holes c st r st1 hwf hl (taw_start hwf h) h).2.1

section
variable {e a b c a' b' : Handle} {st st1 st2 stp : Store}

theorem AbsLeft.app1 (hv : st.viewE? e = some (.app a b)) (h : AbsLeft names lvls holes a st stp) : AbsLeft names lvls holes e st stp := by
  refine ⟨h.wf, h.ext, ?_⟩
  conv => lhs; rw [taw]
  conv => rhs; rw [taw]
  simp only [hv, h.ext.viewE? hv, h.run]

theorem AbsLeft.app2 (hwf : st.WF) (hl : HolesLive holes st) (hv : st.viewE? e = some (.app a b)) (h1 : taw names lvls holes a st = some (a', st1)) (h : AbsLeft names lvls holes b st1 stp) :
    AbsLeft names lvls holes e st stp := by
  have hx := (taw_ext hwf hl h1).trans h.ext
  refine ⟨h.wf, hx, ?_⟩
  conv => lhs; rw [taw]
  conv => rhs; rw [taw]
  simp only [hv, hx.viewE? hv, h1, taw_found hwf hl h1 h.wf h.ext, h.run]

theorem AbsLeft.lam1 (hv : st.viewE? e = some (.lam a b)) (h : AbsLeft names lvls holes a st stp) : AbsLeft names lvls holes e st stp := by
  refine ⟨h.wf, h.ext, ?_⟩
  conv => lhs; rw [taw]
  conv => rhs; rw [taw]
  simp only [hv, h.ext.viewE? hv, h.run]

theorem AbsLeft.lam2 (hwf : st.WF) (hl : HolesLive holes st) (hv : st.viewE? e = some (.lam a b)) (h1 : taw names lvls holes a st = some (a', st1)) (h : AbsLeft names lvls holes b st1 stp) :
    AbsLeft names lvls holes e st stp := by
  have hx := (taw_ext hwf hl h1).trans h.ext
  refine ⟨h.wf, hx, ?_⟩
  conv => lhs; rw [taw]
  conv => rhs; rw [taw]
  simp only [hv, hx.viewE? hv, h1, taw_found hwf hl h1 h.wf h.ext, h.run]

theorem AbsLeft.pi1 (hv : st.viewE? e = some (.forallE a b)) (h : AbsLeft names lvls holes a st stp) : AbsLeft names lvls holes e st stp := by
  refine ⟨h.wf, h.ext, ?_⟩
  conv => lhs; rw [taw]
  conv => rhs; rw [taw]
  simp only [hv, h.ext.viewE? hv, h.run]

theorem AbsLeft.pi2 (hwf : st.WF) (hl : HolesLive holes st) (hv : st.viewE? e = some (.forallE a b)) (h1 : taw names lvls holes a st = some (a', st1)) (h : AbsLeft names lvls holes b st1 stp) :
    AbsLeft names lvls holes e st stp := by
  have hx := (taw_ext hwf hl h1).trans h.ext
  refine ⟨h.wf, hx, ?_⟩
  conv => lhs; rw [taw]
  conv => rhs; rw [taw]
  simp only [hv, hx.viewE? hv, h1, taw_found hwf hl h1 h.wf h.ext, h.run]

theorem AbsLeft.let1 (hv : st.viewE? e = some (.letE a b c)) (h : AbsLeft names lvls holes a st stp) : AbsLeft names lvls holes e st stp := by
  refine ⟨h.wf, h.ext, ?_⟩
  conv => lhs; rw [taw]
  conv => rhs; rw [taw]
  simp only [hv, h.ext.viewE? hv, h.run]

theorem AbsLeft.let2 (hwf : st.WF) (hl : HolesLive holes st) (hv : st.viewE? e = some (.letE a b c)) (h1 : taw names lvls holes a st = some (a', st1)) (h : AbsLeft names lvls holes b st1 stp) :
    AbsLeft names lvls holes e st stp := by
  have hx := (taw_ext hwf hl h1).trans h.ext
  refine ⟨h.wf, hx, ?_⟩
  conv => lhs; rw [taw]
  conv => rhs; rw [taw]
  simp only [hv, hx.viewE? hv, h1, taw_found hwf hl h1 h.wf h.ext, h.run]

theorem AbsLeft.let3 (hwf : st.WF) (hl : HolesLive holes st) (hv : st.viewE? e = some (.letE a b c)) (h1 : taw names lvls holes a st = some (a', st1)) (hwf1 : st1.WF)
    (h2 : taw names lvls holes b st1 = some (b', st2)) (h : AbsLeft names lvls holes c st2 stp) : AbsLeft names lvls holes e st stp := by
  have hx1 := taw_ext hwf hl h1
  have hx2 := (taw_ext hwf1 (hl.ext hx1) h2).trans h.ext
  have hx := hx1.trans hx2
  refine ⟨h.wf, hx, ?_⟩
  conv => lhs; rw [taw]
  conv => rhs; rw [taw]
  simp only [hv, hx.viewE? hv, h1, h2, taw_found hwf hl h1 h.wf hx2, taw_found hwf1 (hl.ext hx1) h2 h.wf h.ext, h.run]

theorem AbsLeft.proj1 {i : Nat} (hv : st.viewE? e = some (.proj a i b)) (h : AbsLeft names lvls holes b st stp) : AbsLeft names lvls holes e st stp := by
  refine ⟨h.wf, h.ext, ?_⟩
  conv => lhs; rw [taw]
  conv => rhs; rw [taw]
  simp only [hv, h.ext.viewE? hv, h.run]

end

end ConLecheX86.F2.Prove.F11.TargetAbs
