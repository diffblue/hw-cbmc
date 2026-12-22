-- IEEE 1076-2008 12.1, 13.1: the entity declaration and its architecture
-- body are one declarative region; the context clause of the entity
-- also applies in the architecture, which has none of its own.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
entity entity_context1 is
  port(a : in std_logic_vector(3 downto 0); o : out std_logic);
end;
architecture rtl of entity_context1 is
  signal u : unsigned(3 downto 0);
begin
  u <= unsigned(a) + 1;
  o <= u(0);
  p1: assert u = unsigned(a) + 1;
end;
