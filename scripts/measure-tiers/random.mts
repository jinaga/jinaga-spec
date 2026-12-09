// The one pseudo-random generator of the measurement scripts: mulberry32, in
// 32-bit integer arithmetic (`Math.imul`), so every seed gives its own exact
// sequence. (A linear congruential step computed in doubles loses the low bits
// once the product passes 2^53, and different seeds then converge.)
export function randomFrom(seed: number) {
  let a = seed >>> 0;
  const rand = (): number => {
    a = (a + 0x6d2b79f5) >>> 0;
    let t = Math.imul(a ^ (a >>> 15), a | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
  const below = (n: number): number => Math.floor(rand() * n);
  const pick = <T,>(xs: T[]): T => xs[below(xs.length)];
  return { rand, below, pick };
}
