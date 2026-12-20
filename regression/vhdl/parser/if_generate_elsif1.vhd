-- IEEE 1076-2008 11.8: an if generate statement with elsif and else
-- alternatives (new in VHDL-2008); the else of the conditional signal
-- assignments must not be confused with else generate
library ieee;
use ieee.std_logic_1164.all;
entity if_generate_elsif1 is
  generic(MODE : natural := 1);
  port(a, b, s : in std_logic; y : out std_logic);
end;
architecture rtl of if_generate_elsif1 is
begin
  gen: if MODE = 0 generate
    y <= a when s = '1' else b;
  elsif MODE = 1 generate
    signal t : std_logic;
  begin
    t <= a and b;
    y <= t when s = '1' else not t;
  else generate
    y <= '0';
  end generate gen;
end;
