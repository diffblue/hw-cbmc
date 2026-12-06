-- IEEE 1076-2008 9.3.5: a qualified expression of an unconstrained
-- array type takes its length from the literal
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
entity qualified_unsigned1 is
  port(y : out unsigned(3 downto 0));
end;
architecture rtl of qualified_unsigned1 is
  -- a qualified expression is a primary, not a name, and hence cannot
  -- be the prefix of an attribute name (8.1); the constant can
  constant c : unsigned := unsigned'("0011");
begin
  y <= unsigned'("0011");
  p1: assert y = 3;
  p2: assert c'length = 4;
end;
