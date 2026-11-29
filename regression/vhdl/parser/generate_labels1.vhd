-- IEEE 1076-2008 11.8: alternative labels of if and case generate
-- statements, repeated at the end of the generate statement bodies
library ieee;
use ieee.std_logic_1164.all;
entity generate_labels1 is
  generic(MODE : natural := 1);
  port(a, b : in std_logic; y, z : out std_logic);
end;
architecture rtl of generate_labels1 is
begin
  g1: if fast : MODE = 0 generate
    y <= a;
  end fast;
  elsif slow : MODE = 1 generate
    signal t : std_logic;
  begin
    t <= a and b;
    y <= t;
  end SLOW;
  else other : generate
    y <= '0';
  end other;
  end generate g1;

  g2: case MODE generate
    when zero : 0 =>
      z <= '0';
    end zero;
    when rest : others =>
      z <= b;
    end rest;
  end generate;
end;
