"""Generate a separate sitemap of published Soro articles."""

import json
import re
from pathlib import Path
from urllib.parse import urlencode
from urllib.request import Request, urlopen
import xml.etree.ElementTree as ET


EMBED = 'https://app.trysoro.com/api/embed/09431eeb-179b-4674-b040-9e369e19a223'

BASE = 'https://www.trackreporter.com/blog/'

OUTPUT = Path('sitemap-soro.xml')

NS = 'http://www.sitemaps.org/schemas/sitemap/0.9'


def read_variable(script, variable):

    pattern = (
        r'\b(?:(?:var|let|const)\s+)?'
        r'(?:window\.)?'
        + re.escape(variable)
        + r'\s*=\s*'
    )

    match = re.search(pattern, script)

    if not match:
        return None

    value, _ = json.JSONDecoder().raw_decode(
        script[match.end():].lstrip()
    )

    return value


def build(script):

    # New Soro format
    first_page = read_variable(
        script,
        'SORO_FIRST_PAGE'
    )

    if first_page is not None:

        print('Detected NEW Soro format: SORO_FIRST_PAGE')

        if not isinstance(first_page, dict):
            raise ValueError('Invalid SORO_FIRST_PAGE format')

        articles = first_page.get('articles')

        page = first_page.get('page')
        total_pages = first_page.get('totalPages')

        print(f'Current page: {page}')
        print(f'Total pages: {total_pages}')

        # Protect the existing sitemap if pagination
        # requires downloading additional pages.
        if page != 1 or total_pages != 1:
            raise ValueError(
                'Multiple or unknown Soro pages detected; '
                'existing sitemap preserved'
            )

    else:

        # Backward compatibility with old Soro format
        print('Checking OLD Soro format: SORO_ARTICLES')

        articles = read_variable(
            script,
            'SORO_ARTICLES'
        )

    if not isinstance(articles, list) or not articles:
        raise ValueError(
            'No published articles returned; '
            'existing sitemap preserved'
        )

    print(f'Published articles found: {len(articles)}')

    slugs = set()

    for article in articles:

        slug = (
            article.get('slug')
            if isinstance(article, dict)
            else None
        )

        if not isinstance(slug, str) or not slug.strip():
            raise ValueError(
                'Invalid article slug; '
                'existing sitemap preserved'
            )

        slug = slug.strip()

        slugs.add(slug)

        print(f'Article: {slug}')

    ET.register_namespace('', NS)

    root = ET.Element(f'{{{NS}}}urlset')

    for slug in sorted(slugs):

        url = ET.SubElement(
            root,
            f'{{{NS}}}url'
        )

        ET.SubElement(
            url,
            f'{{{NS}}}loc'
        ).text = BASE + '?' + urlencode({
            'post': slug
        })

    ET.indent(root)

    print(f'Unique article URLs: {len(slugs)}')

    return ET.tostring(
        root,
        encoding='utf-8',
        xml_declaration=True
    ) + b'\n'


def main():

    request = Request(
        EMBED,
        headers={
            'User-Agent': 'Mozilla/5.0',
            'Referer': BASE,
            'Accept': '*/*'
        }
    )

    print('Downloading Soro articles...')

    with urlopen(request, timeout=30) as response:

        script = response.read().decode(
            'utf-8',
            errors='replace'
        )

        print('HTTP status:', response.status)
        print('Response length:', len(script))

        print(
            'SORO_ARTICLES present:',
            'SORO_ARTICLES' in script
        )

        print(
            'SORO_FIRST_PAGE present:',
            'SORO_FIRST_PAGE' in script
        )

    xml = build(script)

    if OUTPUT.exists() and OUTPUT.read_bytes() == xml:

        print('Sitemap is already up to date')

        return

    temp = OUTPUT.with_suffix('.xml.tmp')

    temp.write_bytes(xml)

    temp.replace(OUTPUT)

    print(f'SUCCESS: Updated {OUTPUT}')


if __name__ == '__main__':
    main()
