-- IEEE 1076-2008 11.8: a for generate statement whose body has a
-- declarative part, begin, and the optional end; before end generate
library ieee;
use ieee.std_logic_1164.all;
entity for_generate_end1 is
  port(clk : in std_logic; din : in std_logic; dout : out std_logic);
end;
architecture rtl of for_generate_end1 is
  constant N : natural := 3;
  signal stage : std_logic_vector(N downto 0);
begin
  stage(0) <= din;
  gen: for i in 1 to N generate
    signal d : std_logic;
    constant K : natural := i;
  begin
    d <= stage(i - 1);
    reg: process(clk)
    begin
      if rising_edge(clk) then
        stage(i) <= d;
      end if;
    end process;
  end;
  end generate gen;
  dout <= stage(N);
end;
