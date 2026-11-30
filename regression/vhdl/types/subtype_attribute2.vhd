-- IEEE 1076-2008 16.2.2: O'subtype is the subtype of an object, and
-- O'element the element subtype of an array object. Both denote a type
-- and can be used wherever a type mark can: in subtype indications, as
-- the prefix of another attribute, in qualified expressions and as a
-- discrete range (5.3.2.1). The prefix may be an indexed, sliced or
-- selected name of an object.
entity subtype_attribute2 is
  port(v : in bit_vector(7 downto 0); y : out bit);
end;
architecture rtl of subtype_attribute2 is
  type rec is record
    f : bit_vector(3 downto 0);
    n : integer range 0 to 7;
  end record;
  signal w : v'subtype;                    -- bit_vector(7 downto 0)
  signal e : v'element;                    -- bit
  signal r : rec;
  signal g : r.f'subtype;                  -- bit_vector(3 downto 0)
  signal h : v(3 downto 0)'subtype;        -- bit_vector(3 downto 0)
  signal m : r.n'subtype;                  -- integer range 0 to 7
  signal cnt : integer range 0 to 8;
  subtype idx is natural range 0 to 3;
  signal q : bit_vector(idx);             -- a subtype name as discrete range
  constant k : v'element := v'element'('1');
  constant z : w'subtype := w'subtype'(x"00");
begin
  w <= v;
  e <= v(0);
  r.f <= v(3 downto 0);
  r.n <= 3;
  g <= r.f;
  h <= v(3 downto 0);
  m <= r.n;
  y <= e;
  q <= v(3 downto 0);

  process(v)
    variable x : v'element;
    variable c : m'subtype;
  begin
    c := 0;
    for i in v'subtype'range loop
      x := v(i);
      if x = '1' and c < 7 then c := c + 1; end if;
    end loop;
    for i in m'subtype loop
      x := w(i);
    end loop;
    cnt <= c;
  end process;

  p1: assert v'subtype'length = 8;
  p2: assert w'subtype'left = 7;
  p3: assert w'subtype'right = 0;
  p4: assert w'subtype'high = 7;
  p5: assert w'subtype'low = 0;
  p6: assert g'length = 4;
  p7: assert h'left = 3;
  p8: assert k = '1';
  p9: assert z'length = 8;
  p10: assert m'subtype'high = 7;
  p11: assert q'length = 4 and q'left = 0;
end;
