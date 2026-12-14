-- IEEE 1076-2008 9.1: a sign may only precede the first term of a
-- simple expression, so a sign after an adding or multiplying operator
-- needs parentheses; nand and nor cannot be chained, xnor can.
-- 9.3.5: a qualified expression is a primary. 15.5.3: based literals.
-- 15.8: bit string literals with underlines.
entity expression_syntax1 is
  port(x, y : in bit);
end;
architecture rtl of expression_syntax1 is
  constant c1 : integer := -1 + (-2) - (-3) * (+4) / (-6) + abs (-8) - (-9);
  constant c2 : integer := - 1 - 2;
  signal s : bit_vector(3 downto 0) := b"1_0_1_0";
  signal s6 : bit_vector(5 downto 0) := o"5_2";
  signal v : bit_vector(1 downto 0) := bit_vector'("10");
begin
  a0: assert c1 = 12;
  a1: assert c2 = -3;
  a2: assert 2#1010# = 10 and 16#fF# = 255 and 8#17# = 15 and 10#9_9# = 99;
  a3: assert s = x"A";
  a4: assert s6 = "101010";
  a5: assert (x nand y) = (not (x and y));
  a6: assert (x nor y) = (not (x or y));
  a7: assert ((x nor y) nor x) = (not ((x nor y) or x));
  a8: assert (x xnor y xnor x) = y;
  a9: assert bit'('1') = '1';
  a10: assert v = "10";
end;
