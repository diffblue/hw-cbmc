-- IEEE 1076-2008 9.2.2: the logical operators are unary reduction
-- operators on one-dimensional arrays of bit, boolean or std_ulogic,
-- e.g. and v, or v, xor v; the result has the element type. Per 9.1,
-- the unary form is a factor, and binds tighter than the binary
-- operators. For a null array, the result is '1' for and, nor and
-- xnor, and '0' for or, nand and xor.
library ieee;
use ieee.std_logic_1164.all;
entity reduction_operators1 is
  port(v : in std_logic_vector(3 downto 0); all_ones, any, parity : out std_logic);
end;
architecture rtl of reduction_operators1 is
  constant ones : bit_vector(3 downto 0) := "1111";
  constant none : bit_vector(0 downto 1) := "";
  type boolean_array is array (0 to 2) of boolean;
  constant bools : boolean_array := (true, false, true);
begin
  all_ones <= and v;
  any <= or v;
  parity <= xor v;

  -- the six operators on a signal
  p0: assert (and v) = (v(3) and v(2) and v(1) and v(0));
  p1: assert (nand v) = not (v(3) and v(2) and v(1) and v(0));
  p2: assert (or v) = (v(3) or v(2) or v(1) or v(0));
  p3: assert (nor v) = not (v(3) or v(2) or v(1) or v(0));
  p4: assert (xor v) = (v(3) xor v(2) xor v(1) xor v(0));
  p5: assert (xnor v) = not (v(3) xor v(2) xor v(1) xor v(0));

  -- the unary form is a factor: and v and v(0) is (and v) and v(0)
  p6: assert (and v and v(0)) = ((and v) and v(0));

  -- constants of bit_vector, with a qualified expression
  p7: assert (and bit_vector'("1111")) = '1';
  p8: assert (xor bit_vector'("1110")) = '1';
  p9: assert (and ones) = '1';
  p10: assert (nor bit_vector'("0000")) = '1';

  -- an array of boolean
  p11: assert (or bools) = true;
  p12: assert (and bools) = false;

  -- null arrays (9.2.2): a null slice and a null constant
  p13: assert (and v(0 downto 1)) = '1';
  p14: assert (or v(0 downto 1)) = '0';
  p15: assert (nand v(0 downto 1)) = '0';
  p16: assert (nor v(0 downto 1)) = '1';
  p17: assert (xor v(0 downto 1)) = '0';
  p18: assert (xnor v(0 downto 1)) = '1';
  p19: assert (and none) = '1';
end;
