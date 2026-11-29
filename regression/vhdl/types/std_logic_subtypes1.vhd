-- IEEE 1164: the subtypes X01, X01Z, UX01 and UX01Z of std_ulogic, and
-- the conversion functions to_X01, to_X01Z, to_UX01 and to_01
library ieee;
use ieee.std_logic_1164.all;
entity std_logic_subtypes1 is
  port(a : in std_logic;
       b : in bit;
       v : in std_logic_vector(3 downto 0);
       y : out X01;
       z : out UX01Z;
       w : out std_logic_vector(3 downto 0));
end;
architecture rtl of std_logic_subtypes1 is
  signal s : UX01 := 'U';
  signal t : X01Z := 'Z';
  signal u : std_ulogic;
begin
  y <= to_X01(a);
  z <= to_UX01(b);
  w <= to_X01Z(v);
  u <= to_01(a, '0');
  p1: assert y = '0' or y = '1' or y = 'X';
  p2: assert X01'left = 'X' and X01'right = '1';
  p3: assert UX01Z'low = 'U' and UX01Z'high = 'Z';
  p4: assert to_01(b) = '1' or to_01(b) = '0';
  p5: assert w = v;
end;
