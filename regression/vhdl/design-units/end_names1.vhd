-- The optional name or label after "end" repeats the name of the
-- construct; identifiers are case insensitive (IEEE 1076-2008 3.2.1,
-- 3.3.1, 4.7, 5.3.3, 10.8, 10.9, 10.10, 11.3, 15.4.2).

package end_names1_pkg is
  type pair_t is record
    first  : bit;
    second : bit;
  end record pair_t;
end package END_NAMES1_PKG;

use work.end_names1_pkg.all;

entity end_names1 is
  port(clk : in bit; a : in bit_vector(3 downto 0); o : out bit);
end entity End_Names1;

architecture rtl of end_names1 is
  signal p : pair_t := (first => '0', second => '0');
begin

  P1: process(clk)
    variable v : bit;
  begin
    if clk'event and clk = '1' then
      L1: if a(0) = '1' then
        v := '1';
      else
        v := '0';
      end if l1;

      l2: case a(1 downto 0) is
        when "00" => p.first <= '0';
        when others => p.first <= '1';
      end case L2;

      l3: for i in 1 to 3 loop
        v := v or a(i);
      end loop l3;

      o <= v;
    end if;
  end process p1;

  check: assert p.second = '0';

end architecture RTL;
