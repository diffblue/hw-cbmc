-- IEEE 1076-2008 6.6.2: an alias of a whole signal as the target of an
-- assignment in a process, and an alias of a record element
library ieee;
use ieee.std_logic_1164.all;

entity alias2 is
  port(
    clk   : in  std_logic;
    valid : in  std_logic;
    data  : in  std_logic_vector(3 downto 0);
    q     : out std_logic_vector(3 downto 0));
end alias2;

architecture rtl of alias2 is

  type pkt_t is record
    valid : std_logic;
    data  : std_logic_vector(3 downto 0);
  end record;

  signal pkt : pkt_t := (valid => '0', data => "0000");
  signal cnt : integer range 0 to 15 := 0;

  -- the alias denotes the signal
  alias counter is cnt;
  -- an alias of a record element, with a subtype indication
  alias pkt_data : std_logic_vector(3 downto 0) is pkt.data;

begin

  process(clk)
    -- an alias declared in a process
    alias pkt_valid is pkt.valid;
  begin
    if rising_edge(clk) then
      pkt_valid <= valid;
      if valid = '1' then
        pkt_data <= data;
      end if;
      if counter = 15 then
        counter <= 0;
      else
        counter <= counter + 1;
      end if;
    end if;
  end process;

  q <= pkt_data;

  p1: assert counter <= 15;
  p2: assert pkt.valid = '1' or pkt_data = "0000";
  p3: assert q = pkt.data;
  p4: assert pkt_data'left = 3;

end rtl;
