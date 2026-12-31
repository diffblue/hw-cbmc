-- IEEE 1076-2008 9.2.5: the concatenation of two elements is defined
-- by the predefined & of a one-dimensional array type with that element
-- type, and yields that array type: bit_vector for bit, the vectors of
-- std_logic_1164 for std_(u)logic, and a user-defined array type for its
-- element type. Character literals take their type from the context.
library ieee;
use ieee.std_logic_1164.all;
entity concatenation_scalars1 is
  port(a, b : in bit; s, t : in std_logic; u, v : in std_ulogic;
       y1, y2, y3 : out bit_vector(1 downto 0);
       y4 : out bit_vector(2 downto 0);
       z : out std_logic_vector(1 downto 0);
       w : out std_ulogic_vector(1 downto 0));
end;
architecture rtl of concatenation_scalars1 is
  type colour is (red, green, blue);
  type colour_vector is array (natural range <>) of colour;
  signal c, d : colour;
  signal cv : colour_vector(1 downto 0);
begin
  y1 <= '0' & '1';
  y2 <= a & b;
  y3 <= '1' & b;
  y4 <= a & '0' & '1';
  z <= s & t;
  w <= u & v;
  cv <= c & d;
  p1: assert y1 = "01";
  p2: assert y2(1) = a and y2(0) = b;
  p3: assert y3(1) = '1' and y3(0) = b;
  p4: assert y4(2) = a and y4(1 downto 0) = "01";
  p5: assert z(1) = s and z(0) = t;
  p6: assert w(1) = u and w(0) = v;
  p7: assert cv(1) = c and cv(0) = d;
end;
