/-
Minimal CSLib-compatible `TimeM` monad (mirrors `Cslib.Algorithms.Lean.TimeM`).
When upstreaming to `leanprover/cslib` (Lean v4.38+), swap this import for
`import Cslib.Algorithms.Lean.TimeM`.
-/
namespace Cslib.Algorithms.Lean

/-- A monad for tracking time complexity of computations. -/
structure TimeM (T : Type u) (α : Type v) where
  ret : α
  time : T

namespace TimeM

protected def pure [Zero T] {α} (a : α) : TimeM T α := ⟨a, 0⟩
instance [Zero T] : Pure (TimeM T) where pure := TimeM.pure

protected def bind {α β} [Add T] (m : TimeM T α) (f : α → TimeM T β) : TimeM T β :=
  let r := f m.ret
  ⟨r.ret, m.time + r.time⟩
instance [Add T] : Bind (TimeM T) where bind := TimeM.bind

instance : Functor (TimeM T) where
  map f x := ⟨f x.ret, x.time⟩

instance [Add T] : Seq (TimeM T) where
  seq f x := ⟨f.ret (x ()).ret, f.time + (x ()).time⟩

instance [Add T] : SeqLeft (TimeM T) where
  seqLeft x y := ⟨x.ret, x.time + (y ()).time⟩

instance [Add T] : SeqRight (TimeM T) where
  seqRight x y := ⟨(y ()).ret, x.time + (y ()).time⟩

instance [Add T] [Zero T] : Monad (TimeM T) where
  pure := Pure.pure
  bind := Bind.bind
  map := Functor.map
  seq := Seq.seq
  seqLeft := SeqLeft.seqLeft
  seqRight := SeqRight.seqRight

@[simp] theorem ret_pure {α} [Zero T] (a : α) : (pure a : TimeM T α).ret = a := rfl
@[simp] theorem ret_bind {α β} [Add T] (m : TimeM T α) (f : α → TimeM T β) :
    (m >>= f).ret = (f m.ret).ret := rfl
@[simp] theorem time_bind {α β} [Add T] (m : TimeM T α) (f : α → TimeM T β) :
    (m >>= f).time = m.time + (f m.ret).time := rfl
@[simp] theorem time_pure {α} [Zero T] (a : α) : (pure a : TimeM T α).time = 0 := rfl

def tick (c : T) : TimeM T PUnit := ⟨.unit, c⟩

@[simp] theorem ret_tick (c : T) : (tick c).ret = () := rfl
@[simp] theorem time_tick (c : T) : (tick c).time = c := rfl

macro "✓[" c:term "]" body:doElem : doElem => `(doElem| do TimeM.tick $c; $body:doElem)
macro "✓" body:doElem : doElem => `(doElem| ✓[1] $body)
scoped notation:max "⟪" tm "⟫" => (TimeM.ret tm)

end TimeM
end Cslib.Algorithms.Lean
