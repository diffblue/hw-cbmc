-- IEEE 1076-2008 5.3.2.1: an array indexed by an enumeration type; the
-- attributes 'left, 'right and 'length (16.2.3), aggregates with named
-- choices (9.3.3.3), slices (8.5) and loops over the index range (10.10)
entity array_enum_index1 is
  port(clk : in bit;
       sel : in bit;
       y : out bit;
       n : out integer range 0 to 7);
end;
architecture rtl of array_enum_index1 is
  type color is (red, green, blue);
  subtype warm is color range red to green;
  type flags is array (color) of bit;
  type counts is array (boolean) of integer;
  type uflags is array (color range <>) of bit;
  type wflags is array (warm) of bit;
  type names is array (color range green to blue) of integer;
  constant f : flags := (red => '1', green => '0', blue => '1');
  constant g : flags := (green => '1', others => '0');
  constant c : counts := (false => 3, true => 4);
  constant u : uflags := "101";
  constant w : wflags := "10";
  constant m : names := (green => 7, blue => 8);
  signal s : flags := (others => '0');
  signal cnt : integer range 0 to 7 := 0;
begin
  y <= f(blue);
  s(green) <= sel;
  process(clk)
    variable k : integer range 0 to 7;
  begin
    if clk'event and clk = '1' then
      k := 0;
      for i in f'range loop
        if f(i) = '1' then
          k := k + 1;
        end if;
      end loop;
      cnt <= k;
    end if;
  end process;
  n <= cnt;
  p1: assert f(red) = '1' and f(green) = '0';
  p2: assert y = '1';
  p3: assert f'left = red and f'right = blue and f'length = 3;
  p4: assert g(green) = '1' and g(red) = '0';
  p5: assert c(true) = 4 and c(false) = 3;
  p6: assert u'left = red and u'right = blue and u(red) = '1';
  p7: assert w'length = 2 and w(green) = '0';
  p8: assert m'left = green and m(blue) = 8;
  p9: assert f(red to green) = "10";
  p10: assert s(blue) = '0';
  p11: assert cnt = 2 or cnt = 0;
end;
