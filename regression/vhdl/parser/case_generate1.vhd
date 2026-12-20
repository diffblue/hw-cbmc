-- IEEE 1076-2008 11.8: a case generate statement (new in VHDL-2008),
-- with choices that are values, a range, and others
library ieee;
use ieee.std_logic_1164.all;
entity case_generate1 is
  generic(WIDTH : natural := 4);
  port(a, b : in std_logic; y : out std_logic);
end;
architecture rtl of case_generate1 is
begin
  gen: case WIDTH generate
    when 0 =>
      y <= '0';
    when 1 | 2 =>
      y <= a;
    when 3 to 7 =>
      signal t : std_logic;
    begin
      t <= a xor b;
      y <= t;
    end;
    when others =>
      y <= a or b;
  end generate gen;
end;
