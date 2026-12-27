-- IEEE 1164: the subtypes X01, X01Z, UX01 and UX01Z of std_ulogic, and
-- the conversion functions to_X01, to_UX01 and to_X01Z
library ieee;
use ieee.std_logic_1164.all;
entity std_logic_subtypes1 is
  port(a : in std_logic; y : out X01);
end;
architecture rtl of std_logic_subtypes1 is
  signal s : UX01 := 'U';
  signal t : X01Z := 'Z';
begin
  y <= to_X01(a);
  p1: assert y = '0' or y = '1' or y = 'X';
end;
