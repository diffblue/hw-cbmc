-- IEEE 1076-2008 12.4: unsigned is declared in package ieee.numeric_std
-- and is not visible without a use clause.
library ieee;
use ieee.std_logic_1164.all;
entity unsigned_without_use is
  port(a : in std_logic_vector(3 downto 0); o : out std_logic_vector(3 downto 0));
end;
architecture rtl of unsigned_without_use is
  signal u : unsigned(3 downto 0); -- illegal: numeric_std is not used
begin
  u <= unsigned(a);
  o <= std_logic_vector(u);
end;
