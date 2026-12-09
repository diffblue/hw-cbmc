-- IEEE 1076-2008 9.2.3: the matching relational operators ?= ?/= ?< ?<=
-- ?> ?>= on bit, std_ulogic and their vectors; the result has the
-- (element) type of the operands, not boolean
library ieee;
use ieee.std_logic_1164.all;
entity matching_equality1 is
  port(a, b : in std_logic_vector(3 downto 0); eq, ne : out std_logic);
end;
architecture rtl of matching_equality1 is
  constant x : std_logic := '1';
  constant y : std_logic := '0';
  constant p : bit := '1';
  constant q : bit := '0';
  constant v : bit_vector(2 downto 0) := "101";
begin
  eq <= a ?= b;
  ne <= a ?/= "1100";

  -- ?= and ?/= on std_logic and bit
  p1: assert (x ?= '1') = '1' and (x ?= y) = '0';
  p2: assert (x ?/= y) = '1' and (y ?/= '0') = '0';
  p3: assert (p ?= '1') = '1' and (p ?/= q) = '1' and (q ?= p) = '0';

  -- the ordering operators on std_logic and bit: '0' < '1'
  p4: assert (y ?< x) = '1' and (x ?< y) = '0' and (x ?< x) = '0';
  p5: assert (y ?<= x) = '1' and (x ?<= x) = '1' and (x ?<= y) = '0';
  p6: assert (x ?> y) = '1' and (y ?> x) = '0' and (x ?> x) = '0';
  p7: assert (x ?>= y) = '1' and (y ?>= y) = '1' and (y ?>= x) = '0';
  p8: assert (q ?< p) = '1' and (p ?<= q) = '0' and (p ?> q) = '1'
      and (q ?>= p) = '0';

  -- ?= and ?/= on vectors of the same length give the element type
  p9: assert (v ?= "101") = '1' and (v ?= "100") = '0';
  p10: assert (v ?/= "100") = '1' and (v ?/= v) = '0';
  p11: assert (a ?= a) = '1' and (a ?/= a) = '0';
  p12: assert (a ?= b) = not (a ?/= b);

  -- the matching operators have the precedence of the relational
  -- operators (9.2.1): the logical operators bind weaker, the adding
  -- operators tighter
  p13: assert (p ?= q xor '1') = '1';
  p14: assert (v ?= v(2 downto 1) & '1') = '1';
end;
