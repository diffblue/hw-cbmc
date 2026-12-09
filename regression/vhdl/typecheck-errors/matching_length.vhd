-- IEEE 1076-2008 9.2.3: the operands of ?= on arrays must have the
-- same length
library ieee;
use ieee.std_logic_1164.all;
entity matching_length is
  port(a : in std_logic_vector(3 downto 0);
       b : in std_logic_vector(2 downto 0);
       y : out std_logic);
end;
architecture rtl of matching_length is
begin
  y <= a ?= b;
end;
