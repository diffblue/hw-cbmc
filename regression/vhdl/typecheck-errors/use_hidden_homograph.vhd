-- IEEE 1076-2008 12.4: two potentially visible declarations that are
-- homographs are not made directly visible; unsigned is declared both
-- in ieee.numeric_std and in ieee.std_logic_arith.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use ieee.std_logic_arith.all;
entity use_hidden_homograph is
  port(a : in std_logic_vector(3 downto 0));
end;
architecture rtl of use_hidden_homograph is
  signal u : unsigned(3 downto 0); -- illegal: hidden by the homograph
begin
end;
