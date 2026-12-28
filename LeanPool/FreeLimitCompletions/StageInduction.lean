/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.FreeLimitCompletions.BasicStates
public import LeanPool.FreeLimitCompletions.BasicGenerates

/-!
# Extensions of a basic sequence, and induction on the stages

Let `s` be a basic sequence of categories over `R`. Arrows of `R` between images of objects can be
lifted after an extension of `s`, and pairs of arrows with the same image can be made equal. If the
family `i` generates `R`, every object of `R` is the image of an object of an extension.

The stages of the basic sequences, with the image of the base, are the members of an inductive class
of categories: the free completions of the small sets, the steps, the 2-colimits of small ordered
diagrams. The proofs of the next files are inductions on this class.

## Main results

* `Seq.ext_adjoin`, `Seq.ext_equalise`, `Seq.ext_object`: the extensions;
* `DGenerates.isIso`: a transformation of `D`-functors which is invertible on a generating family is
  invertible;
* `IsBicolimitD.exists_trans`: a transformation from a 2-colimit is defined by transformations on
  the terms which are compatible on the base only;
* `Cellular`: the inductive class; `BasicSequence.cellular`, `Seq.exists_base`: the stages belong to
  it.
-/

@[expose] public section

universe w' w t u v v₁ u₁

open CategoryTheory Limits Functor

namespace LeanPool.FreeLimitCompletions

noncomputable section

/-! ## Passage to the vertex -/

section Transfer

variable {R : Type u} [Category.{v} R] {X Y Z : Slice R}

theorem Slice.map_func (n : Y ⟶ Z) {x y : Y.cat} (g : x ⟶ y) :
    Z.fn.map ((Slice.func n).map g) = n.iso.hom.app x ≫ Y.fn.map g ≫ n.iso.inv.app y := by
  have h : Z.fn.map ((Slice.func n).map g) ≫ n.iso.hom.app y = n.iso.hom.app x ≫ Y.fn.map g :=
    n.iso.hom.naturality g
  rw [← Category.assoc, ← h, Category.assoc]
  exact ((congrArg (_ ≫ ·) (n.iso.hom_inv_id_app y)).trans (Category.comp_id _)).symm

end Transfer

namespace Seq

open TransfiniteFunctors

variable {D : ShapeClass.{v, t}} {Good : ∀ (R : Type (v + 1)) [Category.{v} R], Prop}
  {R : Type (v + 1)} [Category.{v} R] {I : Type v} {i : I → R}

/-- The property `Q` holds for the morphism to an extension of `s`. -/
def Ext (s : Seq D Good i) (Q : ∀ Y : Slice R, (s.pt ⟶ Y) → Prop) : Prop :=
  ∃ (t : Seq D Good i) (h : s ≤ t), Q t.pt (State.hom h)

variable {s : Seq D Good i} {Q : ∀ Y : Slice R, (s.pt ⟶ Y) → Prop}

theorem Ext.refl (h : Q s.pt (𝟙 _)) : s.Ext Q :=
  ⟨s, le_rfl, (State.hom_refl s).symm ▸ h⟩

theorem Ext.trans {t : Seq D Good i} (h : s ≤ t) (h' : t.Ext fun Y m => Q Y (State.hom h ≫ m)) :
    s.Ext Q := by
  obtain ⟨r, hr, h'⟩ := h'
  exact ⟨r, h.trans hr, (State.hom_trans h hr).symm ▸ h'⟩

variable (s) (hG : GoodClass D Good) [HasDLimits D R]

include hG

/-- Arrows of `R` between images of objects can be lifted. -/
theorem ext_adjoin {κ : Type v} (a b : κ → s.pt.cat)
    (u : ∀ k, s.pt.fn.obj (a k) ⟶ s.pt.fn.obj (b k)) : s.Ext fun Y m =>
      ∃ γ : ∀ k, (Slice.func m).obj (a k) ⟶ (Slice.func m).obj (b k),
        ∀ k, Y.fn.map (γ k) = m.iso.hom.app (a k) ≫ u k ≫ m.iso.inv.app (b k) := by
  obtain ⟨R', _, F, γ, hR', h⟩ := hG.rules.arrowAdjunction s.pt.cat κ a b s.good
  obtain ⟨r, e, hr, he⟩ := h.exists_lift R s.pt.fn u s.isDFunctor_fn
  obtain ⟨t, ht, -, hQ⟩ := s.exists_step (Y := ⟨Cat.of R', r⟩) ⟨F.toCatHom, e⟩ h.hasDLimits hr hR'
    h.isDFunctor (.inr (.inr ⟨κ, a, b, γ, h⟩))
  refine ⟨t, ht, hQ (fun Y m => ∃ γ : ∀ k, (Slice.func m).obj (a k) ⟶ (Slice.func m).obj (b k),
    ∀ k, Y.fn.map (γ k) = m.iso.hom.app (a k) ≫ u k ≫ m.iso.inv.app (b k)) ⟨γ, fun k => ?_⟩⟩
  change r.map (γ k) = e.hom.app (a k) ≫ u k ≫ e.inv.app (b k)
  rw [← Category.assoc, ← he, Category.assoc, e.hom_inv_id_app]
  exact (Category.comp_id _).symm

/-- Pairs of arrows with the same image in `R` can be made equal. -/
theorem ext_equalise {κ : Type v} (a b : κ → s.pt.cat) (f g : ∀ k, a k ⟶ b k)
    (hfg : ∀ k, s.pt.fn.map (f k) = s.pt.fn.map (g k)) : s.Ext fun _ m =>
      ∀ k, (Slice.func m).map (f k) = (Slice.func m).map (g k) := by
  obtain ⟨R', _, F, hR', h⟩ := hG.rules.equalisation s.pt.cat κ a b f g s.good
  obtain ⟨r, hr, ⟨e⟩⟩ := h.exists_lift R s.pt.fn s.isDFunctor_fn hfg
  obtain ⟨t, ht, -, hQ⟩ := s.exists_step (Y := ⟨Cat.of R', r⟩) ⟨F.toCatHom, e⟩ h.hasDLimits hr hR'
    h.isDFunctor (.inr (.inl ⟨κ, a, b, f, g, h⟩))
  exact ⟨t, ht, hQ (fun _ m => ∀ k, (Slice.func m).map (f k) = (Slice.func m).map (g k)) h.map_eq⟩

/-- A small diagram of `R` can be lifted if its objects are lifted. -/
theorem ext_diagram {S : Type v} [SmallCategory S] (d : S ⥤ R) (y : S → s.pt.cat)
    (e : ∀ j, s.pt.fn.obj (y j) ≅ d.obj j) : s.Ext fun Y _ =>
      ∃ d' : S ⥤ Y.cat, Nonempty (d' ⋙ Y.fn ≅ d) := by
  obtain ⟨t₁, h₁, γ, hγ⟩ := s.ext_adjoin hG (κ := Σ p : S × S, p.1 ⟶ p.2) (fun k => y k.1.1)
    (fun k => y k.1.2) fun k => (e _).hom ≫ d.map k.2 ≫ (e _).inv
  let y₁ (j : S) := (Slice.func (State.hom h₁)).obj (y j)
  let e₁ (j : S) : t₁.pt.fn.obj (y₁ j) ≅ d.obj j := (State.hom h₁).iso.app (y j) ≪≫ e j
  let g {j k : S} (f : j ⟶ k) : y₁ j ⟶ y₁ k := γ ⟨(j, k), f⟩
  have hg {j k : S} (f : j ⟶ k) :
      t₁.pt.fn.map (g f) = (e₁ j).hom ≫ d.map f ≫ (e₁ k).inv :=
    (hγ ⟨(j, k), f⟩).trans (by simp [e₁])
  let κ := S ⊕ Σ p : S × S × S, (p.1 ⟶ p.2.1) × (p.2.1 ⟶ p.2.2)
  let a : κ → t₁.pt.cat := Sum.elim y₁ fun k => y₁ k.1.1
  let b : κ → t₁.pt.cat := Sum.elim y₁ fun k => y₁ k.1.2.2
  let f : ∀ k : κ, a k ⟶ b k := Sum.rec (fun j => g (𝟙 j)) fun k => g (k.2.1 ≫ k.2.2)
  let f' : ∀ k : κ, a k ⟶ b k := Sum.rec (fun j => 𝟙 (y₁ j)) fun k => g k.2.1 ≫ g k.2.2
  obtain ⟨t₂, h₂, h⟩ := t₁.ext_equalise hG a b f f' (by
    rintro (j | k)
    · have : (e₁ j).hom ≫ d.map (𝟙 j) ≫ (e₁ j).inv = 𝟙 _ := by simp
      exact (hg (𝟙 j)).trans (this.trans (t₁.pt.fn.map_id (y₁ j)).symm)
    · refine (hg _).trans (Eq.trans ?_ (t₁.pt.fn.map_comp _ _).symm)
      rw [hg, hg]
      simp)
  refine Ext.trans h₁ ⟨t₂, h₂, ?_⟩
  let m := State.hom h₂
  refine ⟨{ obj := fun j => (Slice.func m).obj (y₁ j)
            map := fun f => (Slice.func m).map (g f)
            map_id := fun j => (h (.inl j)).trans ((Slice.func m).map_id _)
            map_comp := fun {j k l} f f' =>
              (h (.inr ⟨(j, k, l), (f, f')⟩)).trans ((Slice.func m).map_comp _ _) },
    ⟨NatIso.ofComponents (fun j => m.iso.app (y₁ j) ≪≫ e₁ j) fun {j k} f => ?_⟩⟩
  refine (congrArg (· ≫ (m.iso.app (y₁ k) ≪≫ e₁ k).hom) ((Slice.map_func m (g f)).trans
    (congrArg (fun x => m.iso.hom.app (y₁ j) ≫ x ≫ m.iso.inv.app (y₁ k)) (hg f)))).trans ?_
  simp

/-- **Every object of `R` is the image of an object of an extension of `s`**, if `i` generates `R`
under the limits and colimits of `D`. -/
theorem ext_object (hi : DGenerates D i) (x : R) :
    s.Ext fun Y _ => ∃ y : Y.cat, Nonempty (Y.fn.obj y ≅ x) := by
  let T (x : R) (Y : Slice R) : Prop := ∃ y : Y.cat, Nonempty (Y.fn.obj y ≅ x)
  have mono {x : R} {Y Z : Slice R} (m : Y ⟶ Z) : T x Y → T x Z := fun ⟨y, ⟨e⟩⟩ =>
    ⟨(Slice.func m).obj y, ⟨m.iso.app y ≪≫ e⟩⟩
  let P : ObjectProperty R := fun x => ∀ s : Seq D Good i, s.Ext fun Y _ => T x Y
  have key {S : Type v} [SmallCategory S] (d : S ⥤ R) (hd : ∀ j, P (d.obj j))
      (s : Seq D Good i) : s.Ext fun Y _ => ∃ d' : S ⥤ Y.cat, Nonempty (d' ⋙ Y.fn ≅ d) := by
    obtain ⟨t, ht, h⟩ := s.exists_all hG (A := S) (fun j Y _ => T (d.obj j) Y)
      (fun j t r h h' => mono (State.hom h')) fun j t h => hd j t
    choose y e using h
    exact .trans ht (t.ext_diagram hG d y fun j => (e j).some)
  refine hi P ⟨fun {x x'} e hx s => ?_⟩ (fun x s => ?_) (fun k => ⟨fun x ⟨p⟩ s => ?_⟩)
    (fun k => ⟨fun x ⟨p⟩ s => ?_⟩) x s
  · obtain ⟨t, h, y, ⟨e'⟩⟩ := hx s
    exact ⟨t, h, y, ⟨e' ≪≫ e⟩⟩
  · refine .refl ?_
    obtain ⟨b, -, ⟨e⟩⟩ := (s.cond 0 bot_le).base rfl
    exact mono (s.Φ.map (homOfLE bot_le) : s.Φ.obj ⟨0, Set.mem_Iic.2 bot_le⟩ ⟶ s.pt)
      ⟨b.obj ⟨x⟩, ⟨e.app ⟨x⟩⟩⟩
  · obtain ⟨t, h, d', ⟨e⟩⟩ := key p.diag p.prop_diag_obj s
    have := t.hasDLimits.hasLimitsOfShape k
    have := t.isDFunctor_fn.1 k
    refine ⟨t, h, limit d', ⟨?_⟩⟩
    exact (isLimitOfPreserves t.pt.fn (limit.isLimit d')).conePointsIsoOfNatIso p.isLimit e
  · obtain ⟨t, h, d', ⟨e⟩⟩ := key p.diag p.prop_diag_obj s
    have := t.hasDLimits.hasColimitsOfShape k
    have := t.isDFunctor_fn.2 k
    refine ⟨t, h, colimit d', ⟨?_⟩⟩
    exact (isColimitOfPreserves t.pt.fn (colimit.isColimit d')).coconePointsIsoOfNatIso
      p.isColimit e

end Seq

/-! ## Arrows of the Grothendieck construction -/

section Arrows

theorem eqToHom_trans₃ {X : Type u} [Category.{v} X] {Y : Type u₁} [Category.{w} Y] (F : Y ⥤ X)
    {a b d e : X} {c : Y} (h₁ : a = b) (h₂ : b = F.obj c) (h₃ : F.obj c = d) (h : a = d)
    (x : d ⟶ e) :
    eqToHom h₁ ≫ eqToHom h₂ ≫ F.map (𝟙 c) ≫ eqToHom h₃ ≫ x = eqToHom h ≫ x := by
  subst h₁ h₂ h₃
  simp

end Arrows

section Iso

variable {D : ShapeClass.{v, t}} {I : Type v} {A : Type u} [Category.{v} A] {b : I → A}

/-- **A transformation of `D`-functors which is invertible on a generating family is
invertible.** -/
theorem DGenerates.isIso (hb : DGenerates D b) {C : Type u₁} [Category.{v₁} C] {F G : A ⥤ C}
    (hF : IsDFunctor D F) (hG : IsDFunctor D G) (α : F ⟶ G) (h : ∀ x, IsIso (α.app (b x))) :
    IsIso α := by
  have : ∀ a, IsIso (α.app a) := by
    let P : ObjectProperty A := fun a => IsIso (α.app a)
    refine hb P ⟨fun {x x'} e hx => (NatTrans.isIso_app_iff_of_iso α e).1 hx⟩ h
      (fun k => ⟨fun x ⟨p⟩ => ?_⟩) (fun k => ⟨fun x ⟨p⟩ => ?_⟩)
    · have := hF.1 k
      have := hG.1 k
      have h₀ : ∀ j, IsIso ((whiskerLeft p.diag α).app j) := p.prop_diag_obj
      have := NatIso.isIso_of_isIso_app (whiskerLeft p.diag α)
      let i := asIso (whiskerLeft p.diag α)
      have h₁ := isLimitOfPreserves F p.isLimit
      have h₂ := isLimitOfPreserves G p.isLimit
      have h₃ : α.app x = (h₁.conePointsIsoOfNatIso h₂ i).hom := h₂.hom_ext fun j => by
        refine Eq.trans ?_ (h₁.conePointsIsoOfNatIso_hom_comp h₂ i j).symm
        exact (α.naturality (p.π.app j)).symm
      change IsIso (α.app x)
      rw [h₃]
      infer_instance
    · have := hF.2 k
      have := hG.2 k
      have h₀ : ∀ j, IsIso ((whiskerLeft p.diag α).app j) := p.prop_diag_obj
      have := NatIso.isIso_of_isIso_app (whiskerLeft p.diag α)
      let i := asIso (whiskerLeft p.diag α)
      have h₁ := isColimitOfPreserves F p.isColimit
      have h₂ := isColimitOfPreserves G p.isColimit
      have h₃ : α.app x = (h₁.coconePointsIsoOfNatIso h₂ i).hom := h₁.hom_ext fun j => by
        refine Eq.trans ?_ (h₁.comp_coconePointsIsoOfNatIso_hom h₂ i j).symm
        exact α.naturality (p.ι.app j)
      change IsIso (α.app x)
      rw [h₃]
      infer_instance
  exact NatIso.isIso_of_isIso_app α

end Iso

section Colim

variable {D : ShapeClass.{v, t}} {I : Type v} {K : Type w'} [SmallCategory K]
  {Ψ : K ⥤ Cat.{v, u}} {X : Type u} [Category.{v} X]

/-- The cocartesian arrow `(k, p) ⟶ (l, Ψ f p)`. -/
abbrev cocart {k l : K} (f : k ⟶ l) (p : Ψ.obj k) :
    (Grothendieck.ι Ψ k).obj p ⟶ (Grothendieck.ι Ψ l).obj ((Ψ.map f).toFunctor.obj p) :=
  (Grothendieck.ιNatTrans f).app p

/-- Two commutative squares side by side. -/
theorem comp_square {C : Type u₁} [Category.{v₁} C] {x y z x' y' z' : C} {f₁ : x ⟶ y} {f₂ : y ⟶ z}
    {f : x ⟶ z} {g₁ : x' ⟶ y'} {g₂ : y' ⟶ z'} {g : x' ⟶ z'} {a : x ⟶ x'} {b : y ⟶ y'} {c : z ⟶ z'}
    (hf : f = f₁ ≫ f₂) (hg : g = g₁ ≫ g₂) (h₁ : f₁ ≫ b = a ≫ g₁) (h₂ : f₂ ≫ c = b ≫ g₂) :
    f ≫ c = a ≫ g := by
  rw [hf, hg, Category.assoc, h₂, reassoc_of% h₁]

/-- A square commutes if it does after composition with two compatible squares. -/
theorem square_of_comp {C : Type u₁} [Category.{v₁} C] {a b b₁ z a' b' b₁' z' : C} {m₁ : a ⟶ b}
    {m₂ : b ⟶ b₁} {m₃ : b₁ ⟶ z} {m : a ⟶ z} {n₁ : a' ⟶ b'} {n₂ : b' ⟶ b₁'} {n₃ : b₁' ⟶ z'}
    {n : a' ⟶ z'} {p : a ⟶ a'} {q : b ⟶ b'} {r : b₁ ⟶ b₁'} {s : z ⟶ z'} (h₀ : Mono n₂)
    (h₃ : Mono n₃) (h₁ : m₂ ≫ r = q ≫ n₂) (h₂ : r ≫ n₃ = m₃ ≫ s) (h : p ≫ n = m ≫ s)
    (hm : m₁ ≫ m₂ ≫ m₃ = m) (hn : n₁ ≫ n₂ ≫ n₃ = n) : m₁ ≫ q = p ≫ n₁ := by
  rw [← cancel_mono n₂, ← cancel_mono n₃]
  simp only [Category.assoc]
  rw [← reassoc_of% h₁, h₂, hn, h, ← hm]
  simp only [Category.assoc]

theorem eqToHom_comp_map_eqToHom_comp {A : Type u} [Category.{v} A] {C : Type u₁} [Category.{v₁} C]
    (F : A ⥤ C) {x y : A} {a b : C} (h₁ : a = F.obj x) (e : x = y) (h₂ : F.obj y = b) (h : a = b) :
    (eqToHom h₁ ≫ F.map (eqToHom e)) ≫ eqToHom h₂ = eqToHom h := by
  subst e h₂ h₁
  simp

/-- A transformation on the Grothendieck construction, from its components on the fibres. -/
theorem naturality_of_fibres {C : Type u₁} [Category.{v₁} C] {F G : Grothendieck Ψ ⥤ C}
    (α : ∀ k, Grothendieck.ι Ψ k ⋙ F ⟶ Grothendieck.ι Ψ k ⋙ G)
    (h : ∀ {k l : K} (f : k ⟶ l) (p : Ψ.obj k),
      F.map (cocart f p) ≫ (α l).app _ = (α k).app p ≫ G.map (cocart f p))
    {x y : Grothendieck Ψ} (a : x ⟶ y) :
    F.map a ≫ (α y.base).app y.fiber = (α x.base).app x.fiber ≫ G.map a := by
  have e : cocart a.base x.fiber ≫ (Grothendieck.ι Ψ y.base).map a.fiber = a := by
    refine Grothendieck.ext _ _ (Category.comp_id _) ?_
    change eqToHom _ ≫ eqToHom _ ≫ (Ψ.map (𝟙 _)).toFunctor.map (𝟙 _) ≫ eqToHom _ ≫ a.fiber = _
    exact (eqToHom_trans₃ _ _ _ _ rfl _).trans (Category.id_comp _)
  have h₁ : F.map a = F.map (cocart a.base x.fiber) ≫
      F.map ((Grothendieck.ι Ψ y.base).map a.fiber) :=
    (congrArg F.map e.symm).trans (F.map_comp _ _)
  have h₂ : G.map a = G.map (cocart a.base x.fiber) ≫
      G.map ((Grothendieck.ι Ψ y.base).map a.fiber) :=
    (congrArg G.map e.symm).trans (G.map_comp _ _)
  have h₃ : F.map ((Grothendieck.ι Ψ y.base).map a.fiber) ≫ (α y.base).app y.fiber =
    (α y.base).app _ ≫ G.map ((Grothendieck.ι Ψ y.base).map a.fiber) :=
      (α y.base).naturality a.fiber
  exact comp_square h₁ h₂ (h _ _) h₃

theorem cocart_comp_eqToHom {k l : K} (f : k ⟶ l) (p : Ψ.obj k) (q : Ψ.obj l)
    (h : (Ψ.map f).toFunctor.obj p = q) :
    cocart f p ≫ (Grothendieck.ι Ψ l).map (eqToHom h) = ⟨f, eqToHom h⟩ := by
  subst h
  rw [eqToHom_refl, CategoryTheory.Functor.map_id]
  exact Category.comp_id _

/-- The images of a family in the terms of a diagram and in the vertex of a pseudo-cocone, with the
coherent isomorphisms with the vertex. -/
structure ColimBase (G : Grothendieck Ψ ⥤ X) (b : ∀ k, I → Ψ.obj k) (c : I → X) where
  tr {k l : K} (f : k ⟶ l) (x : I) : (Ψ.map f).toFunctor.obj (b k x) = b l x
  /-- The isomorphisms with the vertex. -/
  e (k : K) (x : I) : G.obj ⟨k, b k x⟩ ≅ c x
  compat {k l : K} (f : k ⟶ l) (x : I) :
    G.map (cocart f (b k x)) ≫ G.map ((Grothendieck.ι Ψ l).map (eqToHom (tr f x))) ≫ (e l x).hom =
      (e k x).hom

theorem coconeFunctor_map (c : Cocone Ψ) {x y : Grothendieck Ψ} (a : x ⟶ y) :
    ∃ h, (coconeFunctor Ψ c).map a = eqToHom h ≫ (c.ι.app y.base).toFunctor.map a.fiber :=
  ⟨(congrArg (fun m => m.toFunctor.obj x.fiber) (c.w a.base)).symm,
    by simp [coconeFunctor, constProj, Grothendieck.map]⟩

theorem coconeFunctor_map_ι (c : Cocone Ψ) (k : K) {x y : Ψ.obj k} (a : x ⟶ y) :
    (coconeFunctor Ψ c).map ((Grothendieck.ι Ψ k).map a) = (c.ι.app k).toFunctor.map a := by
  obtain ⟨h, e⟩ := coconeFunctor_map c ((Grothendieck.ι Ψ k).map a)
  exact e.trans (eqToHom_comp_map_aux (c.ι.app k).toFunctor _ a h)

/-- The strict case. -/
def ColimBase.ofCocone (c : Cocone Ψ) (b : ∀ k, I → Ψ.obj k) (b' : I → c.pt)
    (h : ∀ {k l : K} (f : k ⟶ l) (x : I), (Ψ.map f).toFunctor.obj (b k x) = b l x)
    (h' : ∀ k x, (c.ι.app k).toFunctor.obj (b k x) = b' x) :
    ColimBase (coconeFunctor Ψ c) b b' where
  tr := h
  e k x := eqToIso (h' k x)
  compat {k l} f x := by
    obtain ⟨h₁, h₂⟩ := coconeFunctor_map c
      (⟨f, eqToHom (h f x)⟩ : (⟨k, b k x⟩ : Grothendieck Ψ) ⟶ ⟨l, b l x⟩)
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ eqToHom (h' l x)) (((coconeFunctor Ψ c).map_comp _ _).symm.trans
      ((congrArg (coconeFunctor Ψ c).map (cocart_comp_eqToHom f _ _ (h f x))).trans h₂))).trans ?_
    exact eqToHom_comp_map_eqToHom_comp (c.ι.app l).toFunctor h₁ (h f x) (h' l x) (h' k x)

/-- **A transformation from a 2-colimit** is defined by transformations on the terms which are
compatible on the base, if the bases generate the terms. -/
theorem IsBicolimitD.exists_trans [Nonempty K] {G : Grothendieck Ψ ⥤ X}
    (h : IsBicolimitD D Ψ X G)
    (hΨ : ∀ {k l : K} (f : k ⟶ l), IsDFunctor D (Ψ.map f).toFunctor) {b : ∀ k, I → Ψ.obj k}
    {c : I → X} (d : ColimBase G b c) (hb : ∀ k, DGenerates D (b k)) {C : Type u} [Category.{v} C]
    [HasDLimits D C] {H H' : X ⥤ C} (hH : IsDFunctor D H) (hH' : IsDFunctor D H')
    (ε : ∀ k, Grothendieck.ι Ψ k ⋙ G ⋙ H ⟶ Grothendieck.ι Ψ k ⋙ G ⋙ H')
    (σ : ∀ x, H.obj (c x) ⟶ H'.obj (c x))
    (hε : ∀ k x, (ε k).app (b k x) ≫ H'.map (d.e k x).hom = H.map (d.e k x).hom ≫ σ x) :
    ∃ τ : H ⟶ H', ∀ x, τ.app (c x) = σ x := by
  let α (y : Grothendieck Ψ) : (G ⋙ H).obj y ⟶ (G ⋙ H').obj y := (ε y.base).app y.fiber
  have h₁ {k l : K} (f : k ⟶ l) : whiskerRight (Grothendieck.ιNatTrans f) (G ⋙ H) ≫
      whiskerLeft (Ψ.map f).toFunctor (ε l) =
        ε k ≫ whiskerRight (Grothendieck.ιNatTrans f) (G ⋙ H') := by
    refine (hb k).whiskerLeft_injective D ((h.isPseudoCocone.2 k).comp D hH)
      ((hΨ f).comp D ((h.isPseudoCocone.2 l).comp D hH')) fun x => ?_
    change H.map (G.map (cocart f (b k x))) ≫ (ε l).app _ =
      (ε k).app (b k x) ≫ H'.map (G.map (cocart f (b k x)))
    have : IsIso (G.map ((Grothendieck.ι Ψ l).map (eqToHom (d.tr f x)))) := inferInstanceAs
      (IsIso ((Grothendieck.ι Ψ l ⋙ G).map (eqToHom (d.tr f x))))
    have h₂ : H.map (G.map ((Grothendieck.ι Ψ l).map (eqToHom (d.tr f x)))) ≫ (ε l).app (b l x) =
      (ε l).app _ ≫ H'.map (G.map ((Grothendieck.ι Ψ l).map (eqToHom (d.tr f x)))) :=
        (ε l).naturality (eqToHom (d.tr f x))
    have hm {H : X ⥤ C} : H.map (G.map (cocart f (b k x))) ≫
        H.map (G.map ((Grothendieck.ι Ψ l).map (eqToHom (d.tr f x)))) ≫ H.map (d.e l x).hom =
          H.map (d.e k x).hom :=
      (congrArg (_ ≫ ·) (H.map_comp _ _).symm).trans ((H.map_comp _ _).symm.trans
        (congrArg H.map (d.compat f x)))
    exact square_of_comp (IsIso.mono_of_iso (H'.mapIso (asIso
      (G.map ((Grothendieck.ι Ψ l).map (eqToHom (d.tr f x)))))).hom)
      (IsIso.mono_of_iso (H'.mapIso (d.e l x)).hom) h₂ (hε l x) (hε k x) hm hm
  obtain ⟨τ, hτ⟩ := (h.bijective C H H' hH hH').2
    { app := α
      naturality := fun _ _ a => naturality_of_fibres (F := G ⋙ H) (G := G ⋙ H') ε
        (fun f p => congrArg (fun t => NatTrans.app t p) (h₁ f)) a }
  refine ⟨τ, fun x => ?_⟩
  obtain ⟨k⟩ := ‹Nonempty K›
  have h₃ : τ.app (G.obj ⟨k, b k x⟩) = (ε k).app (b k x) :=
    congrArg (fun t => NatTrans.app t (⟨k, b k x⟩ : Grothendieck Ψ)) hτ
  refine (cancel_epi (H.map (d.e k x).hom)).1 ?_
  exact (τ.naturality _).trans ((congrArg (· ≫ H'.map (d.e k x).hom) h₃).trans (hε k x))

end Colim

/-- The categories obtained from the free completion of the small set `I` by steps and by 2-colimits
of small ordered diagrams, with the image of `I`. The stages of the basic sequences are of this
kind. -/
inductive Cellular (D : ShapeClass.{v, t}) {I : Type v} :
    ∀ {A : Type (v + 1)} [Category.{v} A], (I → A) → Prop
  | free {A : Type (v + 1)} [Category.{v} A] (b : Discrete I ⥤ A) :
      IsFreeCompletion D b → Cellular D fun x => b.obj ⟨x⟩
  | step {A A' : Type (v + 1)} [Category.{v} A] [Category.{v} A'] (b : I → A) (F : A ⥤ A') :
      HasDLimits D A → Cellular D b → IsStep D F → Cellular D fun x => F.obj (b x)
  | colim {K : Type w'} [Preorder K] [Nonempty K] [Small.{v} K] (Ψ : K ⥤ Cat.{v, v + 1})
      {X : Type (v + 1)} [Category.{v} X] (G : Grothendieck Ψ ⥤ X) (b : ∀ k, I → Ψ.obj k)
      (c : I → X) (d : ColimBase G b c) : (∀ k, HasDLimits D (Ψ.obj k)) →
      (∀ {k l : K} (f : k ⟶ l), IsDFunctor D (Ψ.map f).toFunctor) →
      IsBicolimitD D Ψ X G → (∀ k, Cellular D (b k)) → Cellular D c
  | iso {A : Type (v + 1)} [Category.{v} A] (b b' : I → A) (e : ∀ x, b x ≅ b' x) :
      Cellular D b → Cellular D b'

namespace Cellular

variable {D : ShapeClass.{v, t}} {I : Type v} {A : Type (v + 1)} [Category.{v} A] {b : I → A}

theorem hasDLimits (h : Cellular.{w'} D b) : HasDLimits D A := by
  induction h with
  | free b h => exact h.hasDLimits
  | step b F _ _ hF =>
    obtain ⟨_, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ := hF <;> exact h.hasDLimits
  | colim Ψ G b c d _ _ h => exact h.hasDLimits
  | iso b b' e _ ih => exact ih

theorem dGenerates (h : Cellular.{w'} D b) : DGenerates D b := by
  induction h with
  | free b h => exact h.dGenerates D
  | step b F _ hb hF ih =>
    have := (Cellular.step b F ‹_› hb hF).hasDLimits
    exact IsStep.dGenerates D ih hF
  | colim Ψ G b c d _ _ h _ ih => exact h.dGenerates D b ih d.e
  | iso b b' e _ ih => exact ih.of_iso D e

end Cellular

section Stages

variable {D : ShapeClass.{v, t}} {I : Type v} {R : Type (v + 1)} [Category.{v} R] {i : I → R}

attribute [local instance] BasicSequence.linearOrder BasicSequence.orderBot
  BasicSequence.orderTop BasicSequence.succOrder BasicSequence.wellFoundedLT

/-- The stages of a basic sequence. -/
theorem BasicSequence.cellular (s : BasicSequence D i) (j : s.J) : Cellular.{v} D (s.stage j) := by
  induction j using SuccOrder.limitRecOn with
  | isMin j hj =>
    obtain rfl := hj.eq_bot
    refine .iso _ _ (fun x => eqToIso ?_) (.free s.base s.isFreeCompletion)
    simp [stage]
  | succ j hj ih =>
    exact .iso _ _ (fun x => eqToIso (obj_map_comp_eq _ _ _ _ _))
      (.step _ _ (s.hasDLimits j) ih (s.isStep j hj))
  | isSuccLimit j hj ih =>
    have : Nonempty (Set.Iio j) := ⟨⟨⊥, hj.bot_lt⟩⟩
    refine .colim (K := Set.Iio j)
      (Monotone.functor (f := fun k : Set.Iio j => k.val) (fun _ _ h => h) ⋙ s.Φ) _
      (fun k => s.stage k.val) _ (.ofCocone _ _ _ (fun f x => ?_) fun k x => ?_)
      (fun k => s.hasDLimits k.val) (fun f => s.isDFunctor _) (s.isBicolimit j hj)
      fun k => ih k.val k.property
    all_goals exact obj_map_comp_eq s.Φ _ _ _ _

variable {Good : ∀ (R : Type (v + 1)) [Category.{v} R], Prop}

open TransfiniteFunctors

/-- The family `β` of the last category of `s` is the image of `I`: in every extension `r` of `s`
there are images of `I` in all the terms, compatible with the functors of `r` and with `β`. -/
def Seq.IsBase (s : Seq D Good i) (β : I → s.pt.cat) : Prop :=
  ∀ (r : Seq D Good i) (_ : s ≤ r), ∃ B : ∀ k : Set.Iic r.len, I → (r.Φ.obj k).cat,
    (∀ k, Cellular.{v + 1} D (B k)) ∧
    (∀ {k l : Set.Iic r.len} (f : k ⟶ l) x, (Slice.func (r.Φ.map f)).obj (B k x) = B l x) ∧
    ∀ j (hj : j ≤ r.len) (h : s ≤ r.res j hj) x,
      B ⟨j, hj⟩ x = (Slice.func (State.hom h)).obj (β x)

theorem Seq.IsBase.hom {s r : Seq D Good i} {β : I → s.pt.cat} (hβ : s.IsBase β) (h : s ≤ r) :
    r.IsBase fun x => (Slice.func (State.hom h)).obj (β x) := by
  intro r' h'
  obtain ⟨B, h₁, h₂, h₃⟩ := hβ r' (h.trans h')
  exact ⟨B, h₁, h₂, fun j hj h'' x => (h₃ j hj (h.trans h'') x).trans
    (congrArg (fun m => (Slice.func m).obj (β x)) (State.hom_trans h h''))⟩

theorem Seq.IsBase.cellular {s : Seq D Good i} {β : I → s.pt.cat} (hβ : s.IsBase β) :
    Cellular.{v + 1} D β := by
  obtain ⟨B, h₁, -, h₃⟩ := hβ s le_rfl
  refine .iso _ _ (fun x => eqToIso ((h₃ s.len le_rfl le_rfl x).trans ?_)) (h₁ _)
  exact congrArg (fun m => (Slice.func m).obj (β x)) (State.hom_refl s)

theorem Seq.exists_base (s : Seq D Good i) : ∃ β : I → s.pt.cat, s.IsBase β := by
  obtain ⟨b, hb, -⟩ := (s.cond 0 bot_le).base rfl
  refine ⟨fun x => (Slice.func (s.Φ.map (homOfLE bot_le : (⟨0, Set.mem_Iic.2 bot_le⟩ :
    Set.Iic s.len) ⟶ ⟨s.len, Set.self_mem_Iic⟩))).obj (b.obj ⟨x⟩), ?_⟩
  rintro r ⟨j₀, hj₀, rfl⟩
  have h0 (k : Ordinal.{v}) : 0 ≤ k := bot_le
  let β (k : Set.Iic r.len) (x : I) : (r.Φ.obj k).cat :=
    (Slice.func (r.Φ.map (homOfLE (h0 k.val) :
      (⟨0, Set.mem_Iic.2 bot_le⟩ : Set.Iic r.len) ⟶ k))).obj (b.obj ⟨x⟩)
  have hβ {k l : Set.Iic r.len} (f : k ⟶ l) (x : I) :
      (Slice.func (r.Φ.map f)).obj (β k x) = β l x :=
    congrArg (fun m => (Slice.func m).obj (b.obj ⟨x⟩)) (r.Φ.map_comp (homOfLE (h0 k.val) :
      (⟨0, Set.mem_Iic.2 bot_le⟩ : Set.Iic r.len) ⟶ k) f).symm
  have key (k : Ordinal.{v}) (hk : k ≤ r.len) : Cellular.{v + 1} D (β ⟨k, hk⟩) := by
    induction k using Ordinal.limitRecOn with
    | zero =>
      refine .iso _ _ (fun x => eqToIso ?_) (.free b hb)
      exact (congrArg (fun m => (Slice.func m).obj (b.obj ⟨x⟩)) (r.Φ.map_id _)).symm
    | add_one k ih =>
      have hk' : k < Order.succ k := Order.lt_succ k
      refine .iso _ _ (fun x => eqToIso ?_) (.step _ _ (r.cond k (hk'.le.trans hk)).hasDLimits
        (ih (hk'.le.trans hk)) ((r.cond _ hk).step ⟨k, hk'⟩ rfl))
      exact hβ (homOfLE hk'.le : (⟨k, hk'.le.trans hk⟩ : Set.Iic r.len) ⟶ ⟨_, hk⟩) x
    | limit k hk₀ ih =>
      have : Nonempty (Set.Iio k) := ⟨⟨0, hk₀.bot_lt⟩⟩
      have hc := r.cond k hk
      refine .colim _ _ (fun l => β ⟨l.val, (le_of_lt l.property).trans hk⟩) _
        (.ofCocone _ _ _ (fun f x => ?_) fun k x => ?_)
        (fun l => (r.cond l.val ((le_of_lt l.property).trans hk)).hasDLimits)
        (fun f => SeqCond.isDFunctor_map (fun l hl => r.cond l (hl.le.trans hk)) f) (hc.limit hk₀)
        fun l => ih l.val l.property _
      · exact hβ _ x
      · exact hβ _ x
  refine ⟨β, fun k => key k.val k.property, hβ, fun j hj h x => ?_⟩
  obtain ⟨j', hj', h'⟩ := h
  obtain rfl : j' = j₀ := congrArg State.len h'
  have h₁ := State.hom_res (r.res j hj) j' hj'
  refine Eq.trans ?_ (congrArg (fun m => (Slice.func m).obj _) h₁).symm
  exact (hβ (homOfLE hj' : (⟨j', Set.mem_Iic.2 hj₀⟩ : Set.Iic r.len) ⟶ ⟨j, hj⟩) x).symm

end Stages

end

end LeanPool.FreeLimitCompletions
