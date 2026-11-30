-- IEEE 1076-2008 9.2.3: a string literal operand of ?/= takes the
-- type of the other operand, and must have its length (15.8)
library ieee;
use ieee.std_logic_1164.all;
entity matching_literal_length is
  port(a : in std_logic_vector(3 downto 0); y : out std_logic);
end;
architecture rtl of matching_literal_length is
begin
  y <= a ?/= "110";
end;
